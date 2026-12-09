import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../support/Core.bend as Key
import ../admitted/Span.bend as Ends
import ../inclusion/Ambient.bend as Ambient
import ./Image.bend as Image

# Q1: join witnesses construct an actual composable pair of original links.
# Only the shared subset's ambient embedding reflects middle-object equality.
# [proof->req~reusable-span-laws~1]
# [proof->req~span-composition~1]
def forward(-U: Data, -A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
               +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, +fc: Fn.Code<C,U>,
               injective: Ambient.Injective(B,U,fb), -x: U, -z: U,
               joined: Image.RelationalJoin(U,Image.Relation(U,A,B,H,q,fa,fb),Image.Relation(U,B,C,K,r,fb,fc),x,z)) ->
    Image.Relation(U,A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),fa,fc,x,z):
  match q r fb:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}} Fn.Code{bv}:
      match joined:
        case (y,(Image.Traversal{h,a,b,hs,ht,from,to},Image.Traversal{k,b2,c,ks,kt,from2,to2})):
          Image.Traversal{Key.Pullback{h,k,Equal.trans(B,qt(h),b,rs(k),ht,
            Equal.trans(B,b,b2,rs(k),injective(b,b2,Equal.trans(U,bv(b),y,bv(b2),to,Equal.sym(U,bv(b2),y,from2))),Equal.sym(B,rs(k),b2,ks)))},a,c,hs,kt,from,to2}

def middle_at(-U: Data, -A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                     -qs: H -> A, -qt: H -> B, -rs: K -> B, -rt: K -> C,
                     -fa: Fn.Code<A,U>, -bv: B -> U, -fc: Fn.Code<C,U>,
                     +h: H, +k: K, +a: A, +b: B, +c: C, -x: U, -z: U,
                     +matching: {qt(h) == rs(k) : B}, hs: {qs(h) == a : A}, ht: {rt(k) == c : C},
                     from: Ambient.Equal(A,U,U,fa,Fn.identity(U),a,x), to: Ambient.Equal(C,U,U,fc,Fn.identity(U),c,z),
                     +owned: {b == qt(h) : B}, +y: U, +image: {y == bv(b) : U}) ->
    Image.RelationalJoin(U,Image.Relation(U,A,B,H,Raw.Code{Fn.Code{qs},Fn.Code{qt}},fa,Fn.Code{bv}),Image.Relation(U,B,C,K,Raw.Code{Fn.Code{rs},Fn.Code{rt}},Fn.Code{bv},fc),x,z):
  (y,(Image.Traversal{h,a,b,hs,Equal.sym(B,b,qt(h),owned),from,Equal.sym(U,y,bv(b),image)},
    Image.Traversal{k,b,c,Equal.trans(B,rs(k),qt(h),b,Equal.sym(B,qt(h),rs(k),matching),Equal.sym(B,b,qt(h),owned)),ht,Equal.sym(U,y,bv(b),image),to}))

def middle_ambient(-U: Data, -A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                     -qs: H -> A, -qt: H -> B, -rs: K -> B, -rt: K -> C,
                     -fa: Fn.Code<A,U>, -bv: B -> U, -fc: Fn.Code<C,U>,
                     +h: H, +k: K, +a: A, +b: B, +c: C, -x: U, -z: U,
                     +matching: {qt(h) == rs(k) : B}, hs: {qs(h) == a : A}, ht: {rt(k) == c : C},
                     from: Ambient.Equal(A,U,U,fa,Fn.identity(U),a,x), to: Ambient.Equal(C,U,U,fc,Fn.identity(U),c,z),
                     +owned: {b == qt(h) : B}, result: &y: U -> {y == bv(b) : U}) ->
    Image.RelationalJoin(U,Image.Relation(U,A,B,H,Raw.Code{Fn.Code{qs},Fn.Code{qt}},fa,Fn.Code{bv}),Image.Relation(U,B,C,K,Raw.Code{Fn.Code{rs},Fn.Code{rt}},Fn.Code{bv},fc),x,z):
  match result:
    case (y,image):
      middle_at(U,A,B,C,H,K,qs,qt,rs,rt,fa,bv,fc,h,k,a,b,c,x,z,matching,hs,ht,from,to,owned,y,image)

def middle(-U: Data, -A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
              -qs: H -> A, -qt: H -> B, -rs: K -> B, -rt: K -> C,
              -fa: Fn.Code<A,U>, -bv: B -> U, -fc: Fn.Code<C,U>,
              +h: H, +k: K, +a: A, +c: C, -x: U, -z: U,
              +matching: {qt(h) == rs(k) : B}, hs: {qs(h) == a : A}, ht: {rt(k) == c : C},
              from: Ambient.Equal(A,U,U,fa,Fn.identity(U),a,x), to: Ambient.Equal(C,U,U,fc,Fn.identity(U),c,z),
              live: Fn.Realizes(B,U,Fn.Code{bv}), result: &b: B -> {b == qt(h) : B}) ->
    Image.RelationalJoin(U,Image.Relation(U,A,B,H,Raw.Code{Fn.Code{qs},Fn.Code{qt}},fa,Fn.Code{bv}),Image.Relation(U,B,C,K,Raw.Code{Fn.Code{rs},Fn.Code{rt}},Fn.Code{bv},fc),x,z):
  match result:
    case (+b,eq):
      middle_ambient(U,A,B,C,H,K,qs,qt,rs,rt,fa,bv,fc,h,k,a,b,c,x,z,matching,hs,ht,from,to,eq,live(b))

def backward_pair(-U: Data, -A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                 +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, +fc: Fn.Code<C,U>,
                 target: Fn.Realizes(H,B,Raw.target(A,B,H,q)), ambient: Fn.Realizes(B,U,fb), -x: U, -z: U,
                 +pair: Key.Pullback<A,B,C,H,K,q,r>, +a: A, +c: C,
                 hs: Ends.EqAt(Key.Pullback<A,B,C,H,K,q,r>,A,A,Raw.source(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r)),Fn.identity(A),pair,a),
                 ht: Ends.EqAt(Key.Pullback<A,B,C,H,K,q,r>,C,C,Raw.target(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r)),Fn.identity(C),pair,c),
                 from: Ambient.Equal(A,U,U,fa,Fn.identity(U),a,x), to: Ambient.Equal(C,U,U,fc,Fn.identity(U),c,z)) ->
    Image.RelationalJoin(U,Image.Relation(U,A,B,H,q,fa,fb),Image.Relation(U,B,C,K,r,fb,fc),x,z):
  match q r fb pair:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}} Fn.Code{bv} Key.Pullback{h,k,matching}:
      middle(U,A,B,C,H,K,qs,qt,rs,rt,fa,bv,fc,h,k,a,c,x,z,matching,hs,ht,from,to,ambient,target(h))

# Reduction follows full pullback construction; no composable path is removed.
# [proof->req~reusable-span-laws~1]
# [proof->req~span-composition~1]
def backward(-U: Data, -A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
                +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, +fc: Fn.Code<C,U>,
                target: Fn.Realizes(H,B,Raw.target(A,B,H,q)), ambient: Fn.Realizes(B,U,fb), -x: U, -z: U,
                path: Image.Relation(U,A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),fa,fc,x,z)) ->
    Image.RelationalJoin(U,Image.Relation(U,A,B,H,q,fa,fb),Image.Relation(U,B,C,K,r,fb,fc),x,z):
  match path:
    case Image.Traversal{pair,a,c,hs,ht,from,to}:
      backward_pair(U,A,B,C,H,K,q,r,fa,fb,fc,target,ambient,x,z,pair,a,c,hs,ht,from,to)
