import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../predicates/Unary.bend as Unary
import ../inclusion/Ambient.bend as Ambient

# Appendix 4 navigation traverses an original link and retains actual typed
# endpoints. Its existential set meaning does not count traversal certificates.
# [impl->req~reusable-span-laws~1]
type Traversal<-U: Data, -A: Data, -B: Data, -H: Data,
               -q: Raw.Code<A,B,H>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, -x: U, -y: U> is Data:
  Traversal{+link: H, +source: A, +target: B,
    +source_eq: Ends.EqAt(H,A,A,Raw.source(A,B,H,q),Fn.identity(A),link,source),
    +target_eq: Ends.EqAt(H,B,B,Raw.target(A,B,H,q),Fn.identity(B),link,target),
    +from_eq: Ambient.Equal(A,U,U,fa,Fn.identity(U),source,x),
    +to_eq: Ambient.Equal(B,U,U,fb,Fn.identity(U),target,y)}

# Values membership remains arbitrary affine evidence, separate from the
# copyable witness that identifies the original traversed link.
# [impl->req~reusable-span-laws~1]
type NavigationImage<-U: Data, -A: Data, -B: Data, -H: Data,
           -q: Raw.Code<A,B,H>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, -P: U -> Type, -y: U> is Type:
  NavigationImage{+source: U, +path: Traversal<U,A,B,H,q,fa,fb,source,y>, member: P(source)}

# Existential reduction explicitly retains a link witness. Equality of relation
# tuples is equality of ambient endpoints, not equality of witness records.
def Relation(-U: Data, -A: Data, -B: Data, -H: Data,
                -q: Raw.Code<A,B,H>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, x: U, y: U) -> Type:
  Traversal<U,A,B,H,q,fa,fb,x,y>

def RelationalImage(-U: Data, -P: U -> Type, -R: U -> U -> Type, -y: U) -> Type:
  &x: U -> (P(x) & R(x,y))

def RelationalJoin(-U: Data, -R: U -> U -> Type, -T: U -> U -> Type, -x: U, -z: U) -> Type:
  &y: U -> (R(x,y) & T(y,z))

# [proof->req~reusable-span-laws~1]
def image_span_forward(-U: Data, -A: Data, -B: Data, -H: Data,
                          -q: Raw.Code<A,B,H>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, -P: U -> Type, -y: U,
                          image: RelationalImage(U,P,Relation(U,A,B,H,q,fa,fb),y)) -> NavigationImage<U,A,B,H,q,fa,fb,P,y>:
  match image:
    case (x,(member,path)):
      NavigationImage{x,path,member}

# [proof->req~reusable-span-laws~1]
def image_span_backward(-U: Data, -A: Data, -B: Data, -H: Data,
                           -q: Raw.Code<A,B,H>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, -P: U -> Type, -y: U,
                           image: NavigationImage<U,A,B,H,q,fa,fb,P,y>) -> RelationalImage(U,P,Relation(U,A,B,H,q,fa,fb),y):
  match image:
    case NavigationImage{x,path,member}:
      (x,(member,path))

def EmptySet(-U: Data, x: U) -> Type:
  Empty

# [proof->req~reusable-span-laws~1]
def empty(-U: Data, -A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, -y: U,
             image: NavigationImage<U,A,B,H,q,fa,fb,EmptySet(U),y>) -> Empty:
  match image:
    case NavigationImage{x,path,impossible}:
      impossible

# A target extent member is an actual typed object with the same ambient value.
# [proof->req~reusable-span-laws~1]
def subset(-U: Data, -A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, -P: U -> Type, -y: U,
              image: NavigationImage<U,A,B,H,q,fa,fb,P,y>) -> (&b: B -> Ambient.Equal(B,U,U,fb,Fn.identity(U),b,y)):
  match image:
    case NavigationImage{x,Traversal{h,a,b,source,target,from,to},member}:
      (b,to)

def Singleton(-U: Data, -x: U, y: U) -> Type:
  {y == x : U}

def singleton_targets(-U: Data, -B: Data, -H: Data, -t: H -> B, -bv: B -> U,
                         -h: H, -k: H, -b: B, -d: B, -y: U, -z: U,
                         ht: {t(h) == b : B}, kt: {t(k) == d : B}, to: {bv(b) == z : U}, kto: {bv(d) == y : U},
                         equal: {t(k) == t(h) : B}) -> {y == z : U}:
  Equal.trans(U,y,bv(d),z,Equal.sym(U,bv(d),y,kto),
    Equal.trans(U,bv(d),bv(b),z,Equal.cong(B,U,bv,d,b,
      Equal.trans(B,d,t(k),b,Equal.sym(B,t(k),d,kt),Equal.trans(B,t(k),t(h),b,equal,ht))),to))

def singleton_finish(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
                        -s: H -> A, -t: H -> B, +key: Fn.Code<H,I>, -av: A -> U, -bv: B -> U,
                        +h: H, +k: H, +a: A, -b: B, +c: A, -d: B, -x: U, -z: U, -y: U, -v: U,
                        hs: {s(h) == a : A}, ht: {t(h) == b : B}, from: {av(a) == x : U}, to: {bv(b) == z : U},
                        ks: {s(k) == c : A}, kt: {t(k) == d : B}, kfrom: {av(c) == v : U}, kto: {bv(d) == y : U}, member: {v == x : U},
                        single: Unary.SingleValued(A,B,H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},key),
                        respect: Key.Respect(A,B,H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},key), injective: Ambient.Injective(A,U,Fn.Code{av})) -> {y == z : U}:
  singleton_targets(U,B,H,t,bv,h,k,b,d,y,z,ht,kt,to,kto,
    Key.target_ends(A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},k,h,respect(k,h,single(k,h,
      Equal.trans(A,s(k),c,s(h),ks,Equal.trans(A,c,a,s(h),
        injective(c,a,Equal.trans(U,av(c),v,av(a),kfrom,Equal.trans(U,v,x,av(a),member,Equal.sym(U,av(a),x,from)))),
        Equal.sym(A,s(h),a,hs)))))))

# Only SingleValued on original semantic link keys justifies this conclusion.
# The source subset embedding reflects equality of ambient source objects.
# [proof->req~reusable-span-laws~1]
def singleton_forward(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
                         +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                         single: Unary.SingleValued(A,B,H,I,q,key), respect: Key.Respect(A,B,H,I,q,key), injective: Ambient.Injective(A,U,fa),
                         -x: U, -z: U, -y: U, known: Traversal<U,A,B,H,q,fa,fb,x,z>,
                         image: NavigationImage<U,A,B,H,q,fa,fb,Singleton(U,x),y>) -> {y == z : U}:
  match q fa fb:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Fn.Code{av} Fn.Code{bv}:
      match known:
        case Traversal{h,a,b,hs,ht,from,to}:
          match image:
            case NavigationImage{v,Traversal{k,c,d,ks,kt,kfrom,kto},member}:
              singleton_finish(U,A,B,H,I,s,t,key,av,bv,h,k,a,b,c,d,x,z,y,v,hs,ht,from,to,ks,kt,kfrom,kto,member,single,respect,injective)

# The converse uses the same actual chosen link, with no totality assumption.
# [proof->req~reusable-span-laws~1]
def singleton_backward(-U: Data, -A: Data, -B: Data, -H: Data,
                          +q: Raw.Code<A,B,H>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                          +x: U, -z: U, -y: U, known: Traversal<U,A,B,H,q,fa,fb,x,z>, same: {y == z : U}) ->
    NavigationImage<U,A,B,H,q,fa,fb,Singleton(U,x),y>:
  match fb:
    case Fn.Code{bv}:
      match known:
        case Traversal{h,a,b,source,target,from,to}:
          NavigationImage{x,Traversal{h,a,b,source,target,from,Equal.trans(U,bv(b),z,y,to,Equal.sym(U,y,z,same))},{==}}

# Live endpoint and embedding realizers construct the complete traversal witness.
def walk_ambient(-U: Data, -A: Data, -B: Data, -H: Data,
                    -s: H -> A, -t: H -> B, -av: A -> U, -bv: B -> U, +h: H, +a: A, +b: B,
                    source: {a == s(h) : A}, target: {b == t(h) : B},
                    left: &x: U -> {x == av(a) : U}, right: &y: U -> {y == bv(b) : U}) ->
    &x: U -> (&y: U -> Traversal<U,A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},Fn.Code{av},Fn.Code{bv},x,y>):
  match left:
    case (x,from):
      match right:
        case (y,to):
          (x,(y,Traversal{h,a,b,Equal.sym(A,a,s(h),source),Equal.sym(B,b,t(h),target),Equal.sym(U,x,av(a),from),Equal.sym(U,y,bv(b),to)}))

def walk_ends(-U: Data, -A: Data, -B: Data, -H: Data,
                 -s: H -> A, -t: H -> B, -av: A -> U, -bv: B -> U, +h: H,
                 fa: Fn.Realizes(A,U,Fn.Code{av}), fb: Fn.Realizes(B,U,Fn.Code{bv}),
                 source: &a: A -> {a == s(h) : A}, target: &b: B -> {b == t(h) : B}) ->
    &x: U -> (&y: U -> Traversal<U,A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},Fn.Code{av},Fn.Code{bv},x,y>):
  match source:
    case (+a,sa):
      match target:
        case (+b,tb):
          walk_ambient(U,A,B,H,s,t,av,bv,h,a,b,sa,tb,fa(a),fb(b))

# [proof->req~reusable-span-laws~1]
def walk(-U: Data, -A: Data, -B: Data, -H: Data,
            +q: Raw.Code<A,B,H>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
            valid: Raw.Valid(A,B,H,q), left: Fn.Realizes(A,U,fa), right: Fn.Realizes(B,U,fb), +h: H) ->
    &x: U -> (&y: U -> Traversal<U,A,B,H,q,fa,fb,x,y>):
  match q fa fb:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Fn.Code{av} Fn.Code{bv}:
      match valid:
        case (source,target):
          walk_ends(U,A,B,H,s,t,av,bv,h,left,right,source(h),target(h))
