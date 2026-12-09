import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair
import ../family/Family.bend as Family
import ../support/Core.bend as Key
import ../predicates/Unary.bend as Unary
import ../isomorphism/Iso.bend as Iso
import ../inclusion/Ambient.bend as Ambient
import ../inclusion/Inclusion.bend as Inclusion

# The proof of ambient equality supports a link; the endpoint pair is its identity.
# [impl->req~reusable-span-laws~1]
type Link<-U: Data, -A: Data, -B: Data, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>> is Data:
  Link{+source: A, +target: B, +literal: Ambient.Equal(B,A,U,fb,fa,target,source)}

def source(-U: Data, -A: Data, -B: Data, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, x: Link<U,A,B,fa,fb>) -> A:
  match x:
    case Link{a,b,literal}:
      a

def target(-U: Data, -A: Data, -B: Data, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, x: Link<U,A,B,fa,fb>) -> B:
  match x:
    case Link{a,b,literal}:
      b

def span(-U: Data, -A: Data, -B: Data, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>) -> Raw.Code<A,B,Link<U,A,B,fa,fb>>:
  Raw.Code{Fn.Code{source(U,A,B,fa,fb)},Fn.Code{target(U,A,B,fa,fb)}}

def identity(-U: Data, -A: Data, -B: Data, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, x: Link<U,A,B,fa,fb>) -> Pair.LinkPair<A,B>:
  match x:
    case Link{a,b,literal}:
      Pair.LinkPair{a,b}

def key(-U: Data, -A: Data, -B: Data, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>) -> Fn.Code<Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>>:
  Fn.Code{identity(U,A,B,fa,fb)}

def valid_source(-U: Data, -A: Data, -B: Data, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, +x: Link<U,A,B,fa,fb>) ->
    Fn.RealizationAt(Link<U,A,B,fa,fb>,A,Raw.source(A,B,Link<U,A,B,fa,fb>,span(U,A,B,fa,fb)),x):
  (source(U,A,B,fa,fb,x),{==})

def valid_target(-U: Data, -A: Data, -B: Data, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, +x: Link<U,A,B,fa,fb>) ->
    Fn.RealizationAt(Link<U,A,B,fa,fb>,B,Raw.target(A,B,Link<U,A,B,fa,fb>,span(U,A,B,fa,fb)),x):
  (target(U,A,B,fa,fb,x),{==})

# [proof->req~reusable-span-laws~1]
def valid(-U: Data, -A: Data, -B: Data, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>) -> Raw.Valid(A,B,Link<U,A,B,fa,fb>,span(U,A,B,fa,fb)):
  (x => valid_source(U,A,B,fa,fb,x),x => valid_target(U,A,B,fa,fb,x))

def unique(-U: Data, -A: Data, -B: Data, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
             injective: Ambient.Injective(B,U,fb), -a: A, +x: Link<U,A,B,fa,fb>, +y: Link<U,A,B,fa,fb>,
             sx: Family.Member(A,B,Link<U,A,B,fa,fb>,span(U,A,B,fa,fb),a,x),
             sy: Family.Member(A,B,Link<U,A,B,fa,fb>,span(U,A,B,fa,fb),a,y)) ->
    Key.Same(Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,key(U,A,B,fa,fb),x,y):
  match fa fb:
    case Fn.Code{av} Fn.Code{bv}:
      match x y:
        case Link{ax,bx,lx} Link{ay,by,ly}:
          +same: {ax == ay : A} = Equal.trans(A,ax,a,ay,sx,Equal.sym(A,ay,a,sy))
          Pair.ext(A,B,ax,ay,bx,by,same,injective(bx,by,
            Equal.trans(U,bv(bx),av(ax),bv(by),lx,
              Equal.trans(U,av(ax),av(ay),bv(by),Equal.cong(A,U,av,ax,ay,same),Equal.sym(U,bv(by),av(ay),ly)))))

def SubsetAt(-U: Data, -A: Data, -B: Data, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, -a: A) -> Type:
  &b: B -> Ambient.Equal(B,A,U,fb,fa,b,a)

def subset_finish(-U: Data, -A: Data, -B: Data, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                injective: Ambient.Injective(B,U,fb), +a: A, +b: B, +literal: Ambient.Equal(B,A,U,fb,fa,b,a)) ->
    Inclusion.At<U,A,B,Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,span(U,A,B,fa,fb),key(U,A,B,fa,fb),fa,fb,a>:
  Inclusion.At{Link{a,b,literal},b,{==},{==},literal,x => y => sx => sy => unique(U,A,B,fa,fb,injective,a,x,y,sx,sy)}

def subset_at(-U: Data, -A: Data, -B: Data, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                injective: Ambient.Injective(B,U,fb), +a: A, result: SubsetAt(U,A,B,fa,fb,a)) ->
    Inclusion.At<U,A,B,Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,span(U,A,B,fa,fb),key(U,A,B,fa,fb),fa,fb,a>:
  match result:
    case (b,literal):
      subset_finish(U,A,B,fa,fb,injective,a,b,literal)

# Literal identity inclusion exists exactly when every source object is in the target extent.
# [proof->req~reusable-span-laws~1]
def of_subset(-U: Data, -A: Data, -B: Data, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                injective: Ambient.Injective(B,U,fb), subset: Inclusion.Subset(U,A,B,fa,fb)) ->
    Inclusion.Inclusion(U,A,B,Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,span(U,A,B,fa,fb),key(U,A,B,fa,fb),fa,fb):
  a => subset_at(U,A,B,fa,fb,injective,a,subset(a))

# [proof->req~reusable-span-laws~1]
def to_subset(-U: Data, -A: Data, -B: Data, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                inclusion: Inclusion.Inclusion(U,A,B,Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,span(U,A,B,fa,fb),key(U,A,B,fa,fb),fa,fb)) -> Inclusion.Subset(U,A,B,fa,fb):
  Inclusion.subset(U,A,B,Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,span(U,A,B,fa,fb),key(U,A,B,fa,fb),fa,fb,inclusion)

def relation(-H: Data, -K: Data) -> Iso.Code<H,K>:
  Iso.Code{x => y => Unit}

def from_values_finish(-U: Data, -A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, +x: H,
                 literal: Inclusion.LiteralAt(U,A,B,H,q,fa,fb,x),
                 +a: A, +sa: Ends.EqAt(A,H,A,Fn.identity(A),Raw.source(A,B,H,q),a,x), +b: B, +tb: Ends.EqAt(B,H,B,Fn.identity(B),Raw.target(A,B,H,q),b,x)) ->
    Iso.ForwardAt(A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),relation(H,Link<U,A,B,fa,fb>),x):
  match q fa fb:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Fn.Code{av} Fn.Code{bv}:
      +lit: {bv(b) == av(a) : U} = Equal.trans(U,bv(b),bv(t(x)),av(a),Equal.cong(B,U,bv,b,t(x),tb),
        Equal.trans(U,bv(t(x)),av(s(x)),av(a),literal,Equal.cong(A,U,av,s(x),a,Equal.sym(A,a,s(x),sa))))
      (Link{a,b,lit},Iso.Rel{Iso.Witness{Unit{}},Ends.Ends{Equal.sym(A,a,s(x),sa),Equal.sym(B,b,t(x),tb)}})

def from_values(-U: Data, -A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, +x: H,
                 literal: Inclusion.LiteralAt(U,A,B,H,q,fa,fb,x),
                 sr: Fn.RealizationAt(H,A,Raw.source(A,B,H,q),x), tr: Fn.RealizationAt(H,B,Raw.target(A,B,H,q),x)) ->
    Iso.ForwardAt(A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),relation(H,Link<U,A,B,fa,fb>),x):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match sr:
        case (a,sa):
          match tr:
            case (b,tb):
              from_values_finish(U,A,B,H,q,fa,fb,x,literal,a,sa,b,tb)

def from_link(-U: Data, -A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
               endpoints: Raw.Valid(A,B,H,q), literal: Inclusion.Literal(U,A,B,H,q,fa,fb), +x: H) ->
    Iso.ForwardAt(A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),relation(H,Link<U,A,B,fa,fb>),x):
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match endpoints:
        case (sv,tv):
          from_values(U,A,B,H,q,fa,fb,x,literal(x),sv(x),tv(x))

def to_at(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
            injective: Ambient.Injective(B,U,fb), +a: A, +b: B, +literal: Ambient.Equal(B,A,U,fb,fa,b,a),
            at: Inclusion.At<U,A,B,H,I,q,fi,fa,fb,a>) ->
    Iso.BackwardAt(A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),relation(H,Link<U,A,B,fa,fb>),Link{a,b,literal}):
  match q fa fb:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Fn.Code{av} Fn.Code{bv}:
      match at:
        case Inclusion.At{h,c,owned,target,lit,unique}:
          (h,Iso.Rel{Iso.Witness{Unit{}},Ends.Ends{owned,
            Equal.trans(B,t(h),c,b,target,injective(c,b,Equal.trans(U,bv(c),av(a),bv(b),lit,Equal.sym(U,bv(b),av(a),literal))))}})

def to_link(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
              injective: Ambient.Injective(B,U,fb), inclusion: Inclusion.Inclusion(U,A,B,H,I,q,fi,fa,fb), +y: Link<U,A,B,fa,fb>) ->
    Iso.BackwardAt(A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),relation(H,Link<U,A,B,fa,fb>),y):
  match y:
    case Link{a,b,literal}:
      to_at(U,A,B,H,I,q,fi,fa,fb,injective,a,b,literal,inclusion(a))

def forward_pair(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -rel: Iso.Code<H,K>, -x: H, -x2: H,
                   first: Iso.ForwardAt(A,B,H,K,q,r,rel,x), second: Iso.ForwardAt(A,B,H,K,q,r,rel,x2)) -> Iso.PairAt(A,B,H,K,q,r,rel,x,x2):
  match first:
    case (y,one):
      match second:
        case (y2,two):
          (y,(y2,(one,two)))

def back_pair(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -rel: Iso.Code<H,K>, -y: K, -y2: K,
                first: Iso.BackwardAt(A,B,H,K,q,r,rel,y), second: Iso.BackwardAt(A,B,H,K,q,r,rel,y2)) -> Iso.BackAt(A,B,H,K,q,r,rel,y,y2):
  match first:
    case (x,one):
      match second:
        case (x2,two):
          (x,(x2,(one,two)))

def source_eq(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -x: H, -y: K,
                ends: Ends.Ends<A,B,H,K,q,r,x,y>) -> Ends.EqAt(H,K,A,Raw.source(A,B,H,q),Raw.source(A,B,K,r),x,y):
  match ends:
    case Ends.Ends{source,target}:
      source

def target_eq(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -x: H, -y: K,
                ends: Ends.Ends<A,B,H,K,q,r,x,y>) -> Ends.EqAt(H,K,B,Raw.target(A,B,H,q),Raw.target(A,B,K,r),x,y):
  match ends:
    case Ends.Ends{source,target}:
      target

def link_key(-U: Data, -A: Data, -B: Data, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, +x: Link<U,A,B,fa,fb>, +y: Link<U,A,B,fa,fb>,
               es: {source(U,A,B,fa,fb,x) == source(U,A,B,fa,fb,y) : A}, et: {target(U,A,B,fa,fb,x) == target(U,A,B,fa,fb,y) : B}) ->
    Key.Same(Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,key(U,A,B,fa,fb),x,y):
  match x y:
    case Link{a,b,lit} Link{a2,b2,lit2}:
      Pair.ext(A,B,a,a2,b,b2,es,et)

def key_of_ends(-U: Data, -A: Data, -B: Data, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, +x: Link<U,A,B,fa,fb>, +y: Link<U,A,B,fa,fb>,
                  +ends: Ends.Ends<A,B,Link<U,A,B,fa,fb>,Link<U,A,B,fa,fb>,span(U,A,B,fa,fb),span(U,A,B,fa,fb),x,y>) ->
    Key.Same(Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,key(U,A,B,fa,fb),x,y):
  link_key(U,A,B,fa,fb,x,y,
    source_eq(A,B,Link<U,A,B,fa,fb>,Link<U,A,B,fa,fb>,span(U,A,B,fa,fb),span(U,A,B,fa,fb),x,y,ends),
    target_eq(A,B,Link<U,A,B,fa,fb>,Link<U,A,B,fa,fb>,span(U,A,B,fa,fb),span(U,A,B,fa,fb),x,y,ends))

def out(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
          respect: Key.Respect(A,B,H,I,q,fi), +x: H, +x2: H, +y: Link<U,A,B,fa,fb>, +y2: Link<U,A,B,fa,fb>, same: Key.Same(H,I,fi,x,x2),
          first: Iso.Rel<A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),relation(H,Link<U,A,B,fa,fb>),x,y>,
          second: Iso.Rel<A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),relation(H,Link<U,A,B,fa,fb>),x2,y2>) ->
    Key.Same(Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,key(U,A,B,fa,fb),y,y2):
  key_of_ends(U,A,B,fa,fb,y,y2,
    Ends.ends_trans(A,B,Link<U,A,B,fa,fb>,H,Link<U,A,B,fa,fb>,span(U,A,B,fa,fb),q,span(U,A,B,fa,fb),y,x,y2,
      Ends.ends_sym(A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),x,y,Iso.endpoints(A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),relation(H,Link<U,A,B,fa,fb>),x,y,first)),
      Ends.ends_trans(A,B,H,H,Link<U,A,B,fa,fb>,q,q,span(U,A,B,fa,fb),x,x2,y2,respect(x,x2,same),Iso.endpoints(A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),relation(H,Link<U,A,B,fa,fb>),x2,y2,second))))

def into_eq(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
              single: Unary.SingleValued(A,B,H,I,q,fi), +x: H, +x2: H, +y: Link<U,A,B,fa,fb>, +y2: Link<U,A,B,fa,fb>, same: Key.Same(Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,key(U,A,B,fa,fb),y,y2),
              sx: Ends.EqAt(H,Link<U,A,B,fa,fb>,A,Raw.source(A,B,H,q),Raw.source(A,B,Link<U,A,B,fa,fb>,span(U,A,B,fa,fb)),x,y),
              sy: Ends.EqAt(H,Link<U,A,B,fa,fb>,A,Raw.source(A,B,H,q),Raw.source(A,B,Link<U,A,B,fa,fb>,span(U,A,B,fa,fb)),x2,y2)) -> Key.Same(H,I,fi,x,x2):
  match q y y2:
    case Raw.Code{Fn.Code{s},t} Link{a,b,lit} Link{a2,b2,lit2}:
      single(x,x2,Equal.trans(A,s(x),a,s(x2),sx,
        Equal.trans(A,a,a2,s(x2),Equal.cong(Pair.LinkPair<A,B>,A,Pair.left(A,B),Pair.LinkPair{a,b},Pair.LinkPair{a2,b2},same),Equal.sym(A,s(x2),a2,sy))))

def into(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
           single: Unary.SingleValued(A,B,H,I,q,fi), +x: H, +x2: H, +y: Link<U,A,B,fa,fb>, +y2: Link<U,A,B,fa,fb>, same: Key.Same(Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,key(U,A,B,fa,fb),y,y2),
           first: Iso.Rel<A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),relation(H,Link<U,A,B,fa,fb>),x,y>,
           second: Iso.Rel<A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),relation(H,Link<U,A,B,fa,fb>),x2,y2>) -> Key.Same(H,I,fi,x,x2):
  into_eq(U,A,B,H,I,q,fi,fa,fb,single,x,x2,y,y2,same,
    source_eq(A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),x,y,Iso.endpoints(A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),relation(H,Link<U,A,B,fa,fb>),x,y,first)),
    source_eq(A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),x2,y2,Iso.endpoints(A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),relation(H,Link<U,A,B,fa,fb>),x2,y2,second)))

# Each consumer receives evidence about the same fixed span and ambient maps.
# The mathematical companion proves this packet has exactly Inclusion meaning
# on valid presentations and injective ambient carriers.
# [impl->req~reusable-span-laws~1]
type Inputs<-U: Data, -A: Data, -B: Data, -H: Data, -I: Data, -q: Raw.Code<A,B,H>, -fi: Fn.Code<H,I>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>> is Type:
  Inputs{first_valid: Raw.Valid(A,B,H,q),second_valid: Raw.Valid(A,B,H,q),
    first_literal: Inclusion.Literal(U,A,B,H,q,fa,fb),second_literal: Inclusion.Literal(U,A,B,H,q,fa,fb),
    first_inclusion: Inclusion.Inclusion(U,A,B,H,I,q,fi,fa,fb),second_inclusion: Inclusion.Inclusion(U,A,B,H,I,q,fi,fa,fb),
    first_injective: Ambient.Injective(B,U,fb),second_injective: Ambient.Injective(B,U,fb),
    respect: Key.Respect(A,B,H,I,q,fi),single: Unary.SingleValued(A,B,H,I,q,fi)}

# [proof->req~reusable-span-laws~1]
def normalize(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
                inputs: Inputs<U,A,B,H,I,q,fi,fa,fb>) ->
    Iso.Iso<A,B,H,Link<U,A,B,fa,fb>,I,Pair.LinkPair<A,B>,q,span(U,A,B,fa,fb),fi,key(U,A,B,fa,fb)>:
  match inputs:
    case Inputs{v1,v2,l1,l2,i1,i2,j1,j2,respect,single}:
      Iso.Iso{relation(H,Link<U,A,B,fa,fb>),
        x => x2 => forward_pair(A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),relation(H,Link<U,A,B,fa,fb>),x,x2,from_link(U,A,B,H,q,fa,fb,v1,l1,x),from_link(U,A,B,H,q,fa,fb,v2,l2,x2)),
        y => y2 => back_pair(A,B,H,Link<U,A,B,fa,fb>,q,span(U,A,B,fa,fb),relation(H,Link<U,A,B,fa,fb>),y,y2,to_link(U,A,B,H,I,q,fi,fa,fb,j1,i1,y),to_link(U,A,B,H,I,q,fi,fa,fb,j2,i2,y2)),
        x => x2 => y => y2 => same => first => second => out(U,A,B,H,I,q,fi,fa,fb,respect,x,x2,y,y2,same,first,second),
        x => x2 => y => y2 => same => first => second => into(U,A,B,H,I,q,fi,fa,fb,single,x,x2,y,y2,same,first,second)}
