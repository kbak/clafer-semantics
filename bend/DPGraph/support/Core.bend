import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair

# SoSyM B.1 Definitions 1–5: links retain identities independently of endpoints.
# Supports carry existence; equality compares their realized identity keys.
# Different supports or certificates may describe the same mathematical link.
# [impl->req~span-representation~1]
def Same(-H: Data, -I: Data, id: Fn.Code<H,I>, -x: H, -y: H) -> Data:
  match id:
    case Fn.Code{f}:
      {f(x) == f(y) : I}

def Injective(-A: Data, -B: Data, -H: Data, -I: Data,
              -q: Raw.Code<A,B,H>, +id: Fn.Code<H,I>) -> Type:
  @+x: H -> @+y: H -> Ends.Ends<A,B,H,H,q,q,x,y> -> Same(H,I,id,x,y)

def Matching(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
             q: Raw.Code<A,B,H>, r: Raw.Code<B,C,K>, -h: H, -k: K) -> Data:
  match q r:
    case Raw.Code{qs,Fn.Code{qt}} Raw.Code{Fn.Code{rs},rt}:
      {qt(h) == rs(k) : B}

# SoSyM B.2.1: the pullback retains both original link identities.
# [impl->req~span-composition~1]
type Pullback<-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
              -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>> is Data:
  Pullback{+first: H, +second: K, +matching: Matching(A,B,C,H,K,q,r,first,second)}

def first(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>, p: Pullback<A,B,C,H,K,q,r>) -> H:
  match p:
    case Pullback{h,k,m}:
      h

def second(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>, p: Pullback<A,B,C,H,K,q,r>) -> K:
  match p:
    case Pullback{h,k,m}:
      k

def key_map(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
            -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>, f: H -> I, g: K -> J,
            p: Pullback<A,B,C,H,K,q,r>) -> Pair.LinkPair<I,J>:
  match p:
    case Pullback{h,k,m}:
      Pair.LinkPair{f(h),g(k)}

def pullback_key(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
             -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>, fi: Fn.Code<H,I>, gi: Fn.Code<K,J>) -> Fn.Code<Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>>:
  match fi gi:
    case Fn.Code{f} Fn.Code{g}:
      Fn.Code{key_map(A,B,C,H,K,I,J,q,r,f,g)}

def UniquePaths(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                 +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>) -> Type:
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      @+h: H -> @+k: K -> @+h2: H -> @+k2: K ->
      {qt(h) == rs(k) : B} -> {qt(h2) == rs(k2) : B} ->
      {qs(h) == qs(h2) : A} -> {rt(k) == rt(k2) : C} -> {qt(h) == qt(h2) : B}

# The identity of a composed link excludes its matching certificate.
def converse_at(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
             +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
             hq: Injective(A,B,H,I,q,fi), hr: Injective(B,C,K,J,r,gi), unique: UniquePaths(A,B,C,H,K,q,r),
             +h: H, +k: K, +h2: H, +k2: K,
             +match1: Matching(A,B,C,H,K,q,r,h,k), +match2: Matching(A,B,C,H,K,q,r,h2,k2),
             source: Ends.EqAt(H,H,A,Raw.source(A,B,H,q),Raw.source(A,B,H,q),h,h2),
             target: Ends.EqAt(K,K,C,Raw.target(B,C,K,r),Raw.target(B,C,K,r),k,k2)) ->
    Same(Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),Pullback{h,k,match1},Pullback{h2,k2,match2}):
  match q r fi gi:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}} Fn.Code{f} Fn.Code{g}:
      +es: {qs(h) == qs(h2) : A} = source
      +et: {rt(k) == rt(k2) : C} = target
      +mid: {qt(h) == qt(h2) : B} = unique(h,k,h2,k2,match1,match2,es,et)
      Pair.ext(I,J,f(h),f(h2),g(k),g(k2),hq(h,h2,Ends.Ends{es,mid}),
        hr(k,k2,Ends.Ends{Equal.trans(B,rs(k),qt(h),rs(k2),Equal.sym(B,qt(h),rs(k),match1),
          Equal.trans(B,qt(h),qt(h2),rs(k2),mid,match2)),et}))

# Endpoints are functions of semantic link identity, not of certificate choice.
def Respect(-A: Data, -B: Data, -H: Data, -I: Data, -q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>) -> Type:
  @+x: H -> @+y: H -> Same(H,I,key,x,y) -> Ends.Ends<A,B,H,H,q,q,x,y>

# [impl->req~span-representation~1]
def Valid(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>) -> Type:
  Raw.Valid(A,B,H,q) & (Fn.Realizes(H,I,key) & Respect(A,B,H,I,q,key))

type Presentation<-A: Data, -B: Data, -H: Data, -I: Data> is Type:
  Presentation{+endpoints: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, valid: Valid(A,B,H,I,endpoints,key)}

# [proof->req~span-representation~1]
def same_refl(-H: Data, -I: Data, key: Fn.Code<H,I>, -x: H) -> Same(H,I,key,x,x):
  match key:
    case Fn.Code{f}:
      {==}

# [proof->req~span-representation~1]
def same_sym(-H: Data, -I: Data, +key: Fn.Code<H,I>, -x: H, -y: H, eq: Same(H,I,key,x,y)) -> Same(H,I,key,y,x):
  match key:
    case Fn.Code{f}:
      Equal.sym(I,f(x),f(y),eq)

# [proof->req~span-representation~1]
def same_trans(-H: Data, -I: Data, +key: Fn.Code<H,I>, -x: H, -y: H, -z: H,
               xy: Same(H,I,key,x,y), yz: Same(H,I,key,y,z)) -> Same(H,I,key,x,z):
  match key:
    case Fn.Code{f}:
      Equal.trans(I,f(x),f(y),f(z),xy,yz)

def composition(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>) -> Raw.Code<A,C,Pullback<A,B,C,H,K,q,r>>:
  match q r:
    case Raw.Code{Fn.Code{qs},qt} Raw.Code{rs,Fn.Code{rt}}:
      Raw.Code{Fn.Code{p => qs(first(A,B,C,H,K,q,r,p))},Fn.Code{p => rt(second(A,B,C,H,K,q,r,p))}}

def realize_source(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                   +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, live: Fn.Realizes(H,A,Raw.source(A,B,H,q)),
                   +p: Pullback<A,B,C,H,K,q,r>) ->
    Fn.RealizationAt(Pullback<A,B,C,H,K,q,r>,A,Raw.source(A,C,Pullback<A,B,C,H,K,q,r>,composition(A,B,C,H,K,q,r)),p):
  match q r p:
    case Raw.Code{Fn.Code{qs},qt} Raw.Code{rs,Fn.Code{rt}} Pullback{h,k,m}:
      live(h)

def realize_target(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                   +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, live: Fn.Realizes(K,C,Raw.target(B,C,K,r)),
                   +p: Pullback<A,B,C,H,K,q,r>) ->
    Fn.RealizationAt(Pullback<A,B,C,H,K,q,r>,C,Raw.target(A,C,Pullback<A,B,C,H,K,q,r>,composition(A,B,C,H,K,q,r)),p):
  match q r p:
    case Raw.Code{Fn.Code{qs},qt} Raw.Code{rs,Fn.Code{rt}} Pullback{h,k,m}:
      live(k)

def key_finish(-H: Data, -K: Data, -I: Data, -J: Data, -f: H -> I, -g: K -> J, -h: H, -k: K,
               image1: &i: I -> {i == f(h) : I}, image2: &j: J -> {j == g(k) : J}) ->
    &p: Pair.LinkPair<I,J> -> {p == Pair.LinkPair{f(h),g(k)} : Pair.LinkPair<I,J>}:
  match image1:
    case (i,ei):
      match image2:
        case (j,ej):
          (Pair.LinkPair{i,j},Pair.ext(I,J,i,f(h),j,g(k),ei,ej))

def realize_key(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                live_f: Fn.Realizes(H,I,fi), live_g: Fn.Realizes(K,J,gi), +p: Pullback<A,B,C,H,K,q,r>) ->
    Fn.RealizationAt(Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),p):
  match fi gi p:
    case Fn.Code{f} Fn.Code{g} Pullback{h,k,m}:
      key_finish(H,K,I,J,f,g,h,k,live_f(h),live_g(k))

def outer_ends(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
               +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, -h: H, -k: K, -h2: H, -k2: K,
               -m: Matching(A,B,C,H,K,q,r,h,k), -m2: Matching(A,B,C,H,K,q,r,h2,k2),
               eq: Ends.Ends<A,B,H,H,q,q,h,h2>, er: Ends.Ends<B,C,K,K,r,r,k,k2>) ->
    Ends.Ends<A,C,Pullback<A,B,C,H,K,q,r>,Pullback<A,B,C,H,K,q,r>,composition(A,B,C,H,K,q,r),composition(A,B,C,H,K,q,r),Pullback{h,k,m},Pullback{h2,k2,m2}>:
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match eq er:
        case Ends.Ends{es,et} Ends.Ends{es2,et2}:
          Ends.Ends{es,et2}

def respects_pair_at(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                     -qs: H -> A, -qt: H -> B, -rs: K -> B, -rt: K -> C, -f: H -> I, -g: K -> J,
                     qres: Respect(A,B,H,I,Raw.Code{Fn.Code{qs},Fn.Code{qt}},Fn.Code{f}),
                     rres: Respect(B,C,K,J,Raw.Code{Fn.Code{rs},Fn.Code{rt}},Fn.Code{g}),
                     +h: H, +k: K, +h2: H, +k2: K,
                     -m: {qt(h) == rs(k) : B}, -m2: {qt(h2) == rs(k2) : B},
                     +eq: {Pair.LinkPair{f(h),g(k)} == Pair.LinkPair{f(h2),g(k2)} : Pair.LinkPair<I,J>}) ->
    Ends.Ends<A,C,Pullback<A,B,C,H,K,Raw.Code{Fn.Code{qs},Fn.Code{qt}},Raw.Code{Fn.Code{rs},Fn.Code{rt}}>,Pullback<A,B,C,H,K,Raw.Code{Fn.Code{qs},Fn.Code{qt}},Raw.Code{Fn.Code{rs},Fn.Code{rt}}>,composition(A,B,C,H,K,Raw.Code{Fn.Code{qs},Fn.Code{qt}},Raw.Code{Fn.Code{rs},Fn.Code{rt}}),composition(A,B,C,H,K,Raw.Code{Fn.Code{qs},Fn.Code{qt}},Raw.Code{Fn.Code{rs},Fn.Code{rt}}),Pullback{h,k,m},Pullback{h2,k2,m2}>:
  outer_ends(A,B,C,H,K,Raw.Code{Fn.Code{qs},Fn.Code{qt}},Raw.Code{Fn.Code{rs},Fn.Code{rt}},h,k,h2,k2,m,m2,
    qres(h,h2,Equal.cong(Pair.LinkPair<I,J>,I,Pair.left(I,J),Pair.LinkPair{f(h),g(k)},Pair.LinkPair{f(h2),g(k2)},eq)),
    rres(k,k2,Equal.cong(Pair.LinkPair<I,J>,J,Pair.right(I,J),Pair.LinkPair{f(h),g(k)},Pair.LinkPair{f(h2),g(k2)},eq)))

def composite_respects_at(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                          +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                          qres: Respect(A,B,H,I,q,fi), rres: Respect(B,C,K,J,r,gi),
                          +h: H, +k: K, +h2: H, +k2: K,
                          -m: Matching(A,B,C,H,K,q,r,h,k), -m2: Matching(A,B,C,H,K,q,r,h2,k2),
                          eq: Same(Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),Pullback{h,k,m},Pullback{h2,k2,m2})) ->
    Ends.Ends<A,C,Pullback<A,B,C,H,K,q,r>,Pullback<A,B,C,H,K,q,r>,composition(A,B,C,H,K,q,r),composition(A,B,C,H,K,q,r),Pullback{h,k,m},Pullback{h2,k2,m2}>:
  match q r fi gi:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}} Fn.Code{f} Fn.Code{g}:
      respects_pair_at(A,B,C,H,K,I,J,qs,qt,rs,rt,f,g,qres,rres,h,k,h2,k2,m,m2,eq)

def composite_respects(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                       +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                       qres: Respect(A,B,H,I,q,fi), rres: Respect(B,C,K,J,r,gi),
                       +p: Pullback<A,B,C,H,K,q,r>, +p2: Pullback<A,B,C,H,K,q,r>,
                       eq: Same(Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),p,p2)) ->
    Ends.Ends<A,C,Pullback<A,B,C,H,K,q,r>,Pullback<A,B,C,H,K,q,r>,composition(A,B,C,H,K,q,r),composition(A,B,C,H,K,q,r),p,p2>:
  match p p2:
    case Pullback{h,k,m} Pullback{h2,k2,m2}:
      composite_respects_at(A,B,C,H,K,I,J,q,r,fi,gi,qres,rres,h,k,h2,k2,m,m2,eq)

# Closure preserves arbitrary support carriers and ignores matching certificates.
# [proof->req~span-composition~1]
def pullback_valid(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                   +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                   qv: Valid(A,B,H,I,q,fi), rv: Valid(B,C,K,J,r,gi)) ->
    Valid(A,C,Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,composition(A,B,C,H,K,q,r),pullback_key(A,B,C,H,K,I,J,q,r,fi,gi)):
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match qv:
        case ((qsv,qtv),(qkey,qres)):
          match rv:
            case ((rsv,rtv),(rkey,rres)):
              ((p => realize_source(A,B,C,H,K,q,r,qsv,p),p => realize_target(A,B,C,H,K,q,r,rtv,p)),
                (p => realize_key(A,B,C,H,K,I,J,q,r,fi,gi,qkey,rkey,p),
                 p => p2 => eq => composite_respects(A,B,C,H,K,I,J,q,r,fi,gi,qres,rres,p,p2,eq)))

# [proof->req~span-representation~1]
def certificate_independent(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                            +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                            +h: H, +k: K, m: Matching(A,B,C,H,K,q,r,h,k), m2: Matching(A,B,C,H,K,q,r,h,k)) ->
    Same(Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),Pullback{h,k,m},Pullback{h,k,m2}):
  match fi gi:
    case Fn.Code{f} Fn.Code{g}:
      {==}

# The relation formulation quantifies over all intermediate values.
def UniqueIntermediate(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                       +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>) -> Type:
  @+a: A -> @+c: C -> @+b: B -> @+b2: B ->
  Raw.Red(A,B,H,q,a,b) -> Raw.Red(B,C,K,r,b,c) ->
  Raw.Red(A,B,H,q,a,b2) -> Raw.Red(B,C,K,r,b2,c) -> {b == b2 : B}

# [proof->req~span-relation-composition~1]
def paths_to_unique(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, unique: UniquePaths(A,B,C,H,K,q,r),
                    +a: A, +c: C, +b: B, +b2: B,
                    q1: Raw.Red(A,B,H,q,a,b), r1: Raw.Red(B,C,K,r,b,c),
                    q2: Raw.Red(A,B,H,q,a,b2), r2: Raw.Red(B,C,K,r,b2,c)) -> {b == b2 : B}:
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match q1:
        case (h,(hs,ht)):
          match r1:
            case (k,(ks,kt)):
              match q2:
                case (h2,(hs2,ht2)):
                  match r2:
                    case (k2,(ks2,kt2)):
                      +et: {qt(h) == b : B} = ht
                      +et2: {qt(h2) == b2 : B} = ht2
                      Equal.trans(B,b,qt(h),b2,Equal.sym(B,qt(h),b,et),
                        Equal.trans(B,qt(h),qt(h2),b2,
                          unique(h,k,h2,k2,
                            Equal.trans(B,qt(h),b,rs(k),et,Equal.sym(B,rs(k),b,ks)),
                            Equal.trans(B,qt(h2),b2,rs(k2),et2,Equal.sym(B,rs(k2),b2,ks2)),
                            Equal.trans(A,qs(h),a,qs(h2),hs,Equal.sym(A,qs(h2),a,hs2)),
                            Equal.trans(C,rt(k),c,rt(k2),kt,Equal.sym(C,rt(k2),c,kt2))),et2))

# [proof->req~span-relation-composition~1]
def converse_pairs(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
              +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
              hq: Injective(A,B,H,I,q,fi), hr: Injective(B,C,K,J,r,gi), unique: UniquePaths(A,B,C,H,K,q,r),
              +p: Pullback<A,B,C,H,K,q,r>, +p2: Pullback<A,B,C,H,K,q,r>,
              es: Ends.EqAt(Pullback<A,B,C,H,K,q,r>,Pullback<A,B,C,H,K,q,r>,A,Raw.source(A,C,Pullback<A,B,C,H,K,q,r>,composition(A,B,C,H,K,q,r)),Raw.source(A,C,Pullback<A,B,C,H,K,q,r>,composition(A,B,C,H,K,q,r)),p,p2),
              et: Ends.EqAt(Pullback<A,B,C,H,K,q,r>,Pullback<A,B,C,H,K,q,r>,C,Raw.target(A,C,Pullback<A,B,C,H,K,q,r>,composition(A,B,C,H,K,q,r)),Raw.target(A,C,Pullback<A,B,C,H,K,q,r>,composition(A,B,C,H,K,q,r)),p,p2)) ->
    Same(Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),p,p2):
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match p p2:
        case Pullback{h,k,m} Pullback{h2,k2,m2}:
          converse_at(A,B,C,H,K,I,J,q,r,fi,gi,hq,hr,unique,h,k,h2,k2,m,m2,es,et)

# [proof->req~span-relation-composition~1]
def converse(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
              +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
              hq: Injective(A,B,H,I,q,fi), hr: Injective(B,C,K,J,r,gi), unique: UniquePaths(A,B,C,H,K,q,r),
              +p: Pullback<A,B,C,H,K,q,r>, +p2: Pullback<A,B,C,H,K,q,r>,
              outer: Ends.Ends<A,C,Pullback<A,B,C,H,K,q,r>,Pullback<A,B,C,H,K,q,r>,composition(A,B,C,H,K,q,r),composition(A,B,C,H,K,q,r),p,p2>) ->
    Same(Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),p,p2):
  match outer:
    case Ends.Ends{es,et}:
      converse_pairs(A,B,C,H,K,I,J,q,r,fi,gi,hq,hr,unique,p,p2,es,et)

def target_ends(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -h: H, -h2: H,
                ends: Ends.Ends<A,B,H,H,q,q,h,h2>) -> Ends.EqAt(H,H,B,Raw.target(A,B,H,q),Raw.target(A,B,H,q),h,h2):
  match ends:
    case Ends.Ends{es,et}:
      et

def forward_pair(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                  -qs: H -> A, -qt: H -> B, -f: H -> I, -g: K -> J,
                  respect: Respect(A,B,H,I,Raw.Code{Fn.Code{qs},Fn.Code{qt}},Fn.Code{f}),
                  +h: H, -k: K, +h2: H, -k2: K,
                  keys: {Pair.LinkPair{f(h),g(k)} == Pair.LinkPair{f(h2),g(k2)} : Pair.LinkPair<I,J>}) ->
    {qt(h) == qt(h2) : B}:
  target_ends(A,B,H,Raw.Code{Fn.Code{qs},Fn.Code{qt}},h,h2,
    respect(h,h2,Equal.cong(Pair.LinkPair<I,J>,I,Pair.left(I,J),Pair.LinkPair{f(h),g(k)},Pair.LinkPair{f(h2),g(k2)},keys)))

# [proof->req~span-relation-composition~1]
def forward(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
             +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
             respect: Respect(A,B,H,I,q,fi),
             injective: Injective(A,C,Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,composition(A,B,C,H,K,q,r),pullback_key(A,B,C,H,K,I,J,q,r,fi,gi)),
             +h: H, +k: K, +h2: H, +k2: K,
             +m: Matching(A,B,C,H,K,q,r,h,k), +m2: Matching(A,B,C,H,K,q,r,h2,k2),
             es: Ends.EqAt(H,H,A,Raw.source(A,B,H,q),Raw.source(A,B,H,q),h,h2),
             et: Ends.EqAt(K,K,C,Raw.target(B,C,K,r),Raw.target(B,C,K,r),k,k2)) ->
    Ends.EqAt(H,H,B,Raw.target(A,B,H,q),Raw.target(A,B,H,q),h,h2):
  match q r fi gi:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}} Fn.Code{f} Fn.Code{g}:
      forward_pair(A,B,H,K,I,J,qs,qt,f,g,respect,h,k,h2,k2,
        injective(Pullback{h,k,m},Pullback{h2,k2,m2},Ends.Ends{es,et}))

def unique_finish(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                   -qs: H -> A, -qt: H -> B, -rs: K -> B, -rt: K -> C,
                   unique: UniqueIntermediate(A,B,C,H,K,Raw.Code{Fn.Code{qs},Fn.Code{qt}},Raw.Code{Fn.Code{rs},Fn.Code{rt}}),
                   +h: H, +k: K, +h2: H, +k2: K,
                   +m: {qt(h) == rs(k) : B}, +m2: {qt(h2) == rs(k2) : B},
                   +es: {qs(h) == qs(h2) : A}, +et: {rt(k) == rt(k2) : C},
                   +a: A, +b: B, +b2: B, +c: C,
                   +ea: {a == qs(h) : A}, +eb: {b == qt(h) : B},
                   +eb2: {b2 == rs(k2) : B}, +ec: {c == rt(k) : C}) -> {qt(h) == qt(h2) : B}:
  Equal.trans(B,qt(h),b,qt(h2),Equal.sym(B,b,qt(h),eb),
    Equal.trans(B,b,b2,qt(h2),
      unique(a,c,b,b2,
        (h,(Equal.sym(A,a,qs(h),ea),Equal.sym(B,b,qt(h),eb))),
        (k,(Equal.trans(B,rs(k),qt(h),b,Equal.sym(B,qt(h),rs(k),m),Equal.sym(B,b,qt(h),eb)),Equal.sym(C,c,rt(k),ec))),
        (h2,(Equal.trans(A,qs(h2),qs(h),a,Equal.sym(A,qs(h),qs(h2),es),Equal.sym(A,a,qs(h),ea)),
             Equal.trans(B,qt(h2),rs(k2),b2,m2,Equal.sym(B,b2,rs(k2),eb2)))),
        (k2,(Equal.sym(B,b2,rs(k2),eb2),Equal.trans(C,rt(k2),rt(k),c,Equal.sym(C,rt(k),rt(k2),et),Equal.sym(C,c,rt(k),ec))))),
      Equal.trans(B,b2,rs(k2),qt(h2),eb2,Equal.sym(B,qt(h2),rs(k2),m2))))

def unique_images(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                   +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, unique: UniqueIntermediate(A,B,C,H,K,q,r),
                   +h: H, +k: K, +h2: H, +k2: K,
                   +m: Matching(A,B,C,H,K,q,r,h,k), +m2: Matching(A,B,C,H,K,q,r,h2,k2),
                   es: Ends.EqAt(H,H,A,Raw.source(A,B,H,q),Raw.source(A,B,H,q),h,h2),
                   et: Ends.EqAt(K,K,C,Raw.target(B,C,K,r),Raw.target(B,C,K,r),k,k2),
                   ia: Fn.RealizationAt(H,A,Raw.source(A,B,H,q),h),
                   ib: Fn.RealizationAt(H,B,Raw.target(A,B,H,q),h),
                   ib2: Fn.RealizationAt(K,B,Raw.source(B,C,K,r),k2),
                   ic: Fn.RealizationAt(K,C,Raw.target(B,C,K,r),k)) ->
    Ends.EqAt(H,H,B,Raw.target(A,B,H,q),Raw.target(A,B,H,q),h,h2):
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match ia:
        case (a,ea):
          match ib:
            case (b,eb):
              match ib2:
                case (b2,eb2):
                  match ic:
                    case (c,ec):
                      unique_finish(A,B,C,H,K,qs,qt,rs,rt,unique,h,k,h2,k2,m,m2,es,et,a,b,b2,c,ea,eb,eb2,ec)

# Live endpoint realizers connect erased descriptions to relation witnesses.
# [proof->req~span-relation-composition~1]
def unique_to_paths(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                     +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, qv: Raw.Valid(A,B,H,q), rv: Raw.Valid(B,C,K,r),
                     unique: UniqueIntermediate(A,B,C,H,K,q,r),
                     +h: H, +k: K, +h2: H, +k2: K,
                     +m: Matching(A,B,C,H,K,q,r,h,k), +m2: Matching(A,B,C,H,K,q,r,h2,k2),
                     es: Ends.EqAt(H,H,A,Raw.source(A,B,H,q),Raw.source(A,B,H,q),h,h2),
                     et: Ends.EqAt(K,K,C,Raw.target(B,C,K,r),Raw.target(B,C,K,r),k,k2)) ->
    Ends.EqAt(H,H,B,Raw.target(A,B,H,q),Raw.target(A,B,H,q),h,h2):
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match qv:
        case (qsv,qtv):
          match rv:
            case (rsv,rtv):
              unique_images(A,B,C,H,K,q,r,unique,h,k,h2,k2,m,m2,es,et,qsv(h),qtv(h),rsv(k2),rtv(k))

# SoSyM B.2.1 Q1, with the explicit unique-intermediate condition.
# [proof->req~span-relation-composition~1]
def injective_of_unique(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                         +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                         qv: Valid(A,B,H,I,q,fi), rv: Valid(B,C,K,J,r,gi),
                         hq: Injective(A,B,H,I,q,fi), hr: Injective(B,C,K,J,r,gi),
                         unique: UniqueIntermediate(A,B,C,H,K,q,r)) ->
    Injective(A,C,Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,composition(A,B,C,H,K,q,r),pullback_key(A,B,C,H,K,I,J,q,r,fi,gi)):
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match qv:
        case (qe,(qkey,qres)):
          match rv:
            case (re,(rkey,rres)):
              converse(A,B,C,H,K,I,J,q,r,fi,gi,hq,hr,
                h => k => h2 => k2 => m => m2 => es => et => unique_to_paths(A,B,C,H,K,q,r,qe,re,unique,h,k,h2,k2,m,m2,es,et))

# [proof->req~span-relation-composition~1]
def unique_of_injective(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                         +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                         qv: Valid(A,B,H,I,q,fi), rv: Valid(B,C,K,J,r,gi),
                         injective: Injective(A,C,Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,composition(A,B,C,H,K,q,r),pullback_key(A,B,C,H,K,I,J,q,r,fi,gi))) ->
    UniqueIntermediate(A,B,C,H,K,q,r):
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match qv:
        case (qe,(qkey,qres)):
          paths_to_unique(A,B,C,H,K,q,r,
            h => k => h2 => k2 => m => m2 => es => et => forward(A,B,C,H,K,I,J,q,r,fi,gi,qres,injective,h,k,h2,k2,m,m2,es,et))

def keys_forward_pair(-H: Data, -K: Data, -I: Data, -J: Data, -f: H -> I, -g: K -> J,
                       -h: H, -k: K, -h2: H, -k2: K,
                       +eq: {Pair.LinkPair{f(h),g(k)} == Pair.LinkPair{f(h2),g(k2)} : Pair.LinkPair<I,J>}) ->
    ({f(h) == f(h2) : I} & {g(k) == g(k2) : J}):
  (Equal.cong(Pair.LinkPair<I,J>,I,Pair.left(I,J),Pair.LinkPair{f(h),g(k)},Pair.LinkPair{f(h2),g(k2)},eq),
   Equal.cong(Pair.LinkPair<I,J>,J,Pair.right(I,J),Pair.LinkPair{f(h),g(k)},Pair.LinkPair{f(h2),g(k2)},eq))

# Composite identity is exactly the pair of original semantic identities.
# [proof->req~span-composition~1]
def keys_forward(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                  +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                  +p: Pullback<A,B,C,H,K,q,r>, +p2: Pullback<A,B,C,H,K,q,r>,
                  eq: Same(Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),p,p2)) ->
    (Same(H,I,fi,first(A,B,C,H,K,q,r,p),first(A,B,C,H,K,q,r,p2)) &
     Same(K,J,gi,second(A,B,C,H,K,q,r,p),second(A,B,C,H,K,q,r,p2))):
  match fi gi p p2:
    case Fn.Code{f} Fn.Code{g} Pullback{h,k,m} Pullback{h2,k2,m2}:
      keys_forward_pair(H,K,I,J,f,g,h,k,h2,k2,eq)

# The reverse direction holds for every pair of matching certificates.
# [proof->req~span-composition~1]
def keys_backward(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                   +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
                   +p: Pullback<A,B,C,H,K,q,r>, +p2: Pullback<A,B,C,H,K,q,r>,
                   left: Same(H,I,fi,first(A,B,C,H,K,q,r,p),first(A,B,C,H,K,q,r,p2)),
                   right: Same(K,J,gi,second(A,B,C,H,K,q,r,p),second(A,B,C,H,K,q,r,p2))) ->
    Same(Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),p,p2):
  match fi gi p p2:
    case Fn.Code{f} Fn.Code{g} Pullback{h,k,m} Pullback{h2,k2,m2}:
      Pair.ext(I,J,f(h),f(h2),g(k),g(k2),left,right)
