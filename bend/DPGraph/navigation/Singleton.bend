import Base

# SoSyM Appendix 4 navigation: singleton images follow from link-fiber laws.
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../support/Core.bend as Key
import ../family/Family.bend as Family
import ../predicates/Unary.bend as Unary
import ../inclusion/Ambient.bend as Ambient
import ../functionalkeys/Function.bend as Function
import ../multiplicity/Meaning.bend as Meaning
import ./One.bend as One
import ./OneSpan.bend as OneSpan
import ./Image.bend as Image

# A singleton conclusion retains the actual traversed link and both inclusions.
type SingletonImage<-U: Data, -A: Data, -B: Data, -H: Data,
    -q: Raw.Code<A,B,H>, -fa: Fn.Code<A,U>, -fb: Fn.Code<B,U>, -x: U> is Type:
  SingletonImage{+target: U, +path: Image.Traversal<U,A,B,H,q,fa,fb,x,target>,
    forward: @+y: U -> Image.NavigationImage<U,A,B,H,q,fa,fb,Image.Singleton(U,x),y> -> {y == target : U},
    backward: @+y: U -> {y == target : U} -> Image.NavigationImage<U,A,B,H,q,fa,fb,Image.Singleton(U,x),y>}

# [proof->req~reusable-span-laws~1]
def of_path(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
    +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, +x: U, +z: U,
    +path: Image.Traversal<U,A,B,H,q,fa,fb,x,z>, single: Unary.SingleValued(A,B,H,I,q,key),
    respect: Key.Respect(A,B,H,I,q,key), injective: Ambient.Injective(A,U,fa)) -> SingletonImage<U,A,B,H,q,fa,fb,x>:
  SingletonImage{z,path,
    y => image => Image.singleton_forward(U,A,B,H,I,q,key,fa,fb,single,respect,injective,x,z,y,path,image),
    y => same => Image.singleton_backward(U,A,B,H,q,fa,fb,x,z,y,path,same)}

def ambient_at(-U: Data, -A: Data, -B: Data, -H: Data, -s: H -> A, -t: H -> B,
    -fa: Fn.Code<A,U>, -bv: B -> U, +a: A, +h: H, +b: B, -x: U,
    owned: {s(h) == a : A}, target: {b == t(h) : B}, from: Ambient.Equal(A,U,U,fa,Fn.identity(U),a,x),
    result: &z: U -> {z == bv(b) : U}) -> &z: U -> Image.Traversal<U,A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},fa,Fn.Code{bv},x,z>:
  match result:
    case (z,to):
      (z,Image.Traversal{h,a,b,owned,Equal.sym(B,b,t(h),target),from,Equal.sym(U,z,bv(b),to)})

def target_at(-U: Data, -A: Data, -B: Data, -H: Data, -s: H -> A, -t: H -> B,
    -fa: Fn.Code<A,U>, -bv: B -> U, +a: A, +h: H, -x: U,
    owned: {s(h) == a : A}, from: Ambient.Equal(A,U,U,fa,Fn.identity(U),a,x),
    ambient: Fn.Realizes(B,U,Fn.Code{bv}), result: &b: B -> {b == t(h) : B}) -> &z: U -> Image.Traversal<U,A,B,H,Raw.Code{Fn.Code{s},Fn.Code{t}},fa,Fn.Code{bv},x,z>:
  match result:
    case (+b,target):
      ambient_at(U,A,B,H,s,t,fa,bv,a,h,b,x,owned,target,from,ambient(b))

def chosen(-U: Data, -A: Data, -B: Data, -H: Data,
    +q: Raw.Code<A,B,H>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, +a: A, -x: U,
    from: Ambient.Equal(A,U,U,fa,Fn.identity(U),a,x), target: Fn.Realizes(H,B,Raw.target(A,B,H,q)), ambient: Fn.Realizes(B,U,fb),
    witness: &h: H -> Family.Member(A,B,H,q,a,h)) -> &z: U -> Image.Traversal<U,A,B,H,q,fa,fb,x,z>:
  match q fb:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Fn.Code{bv}:
      match witness:
        case (+h,owned):
          target_at(U,A,B,H,s,t,fa,bv,a,h,x,owned,from,ambient,target(h))

def finish(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
    +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, +x: U,
    single: Unary.SingleValued(A,B,H,I,q,key), respect: Key.Respect(A,B,H,I,q,key), injective: Ambient.Injective(A,U,fa),
    result: &z: U -> Image.Traversal<U,A,B,H,q,fa,fb,x,z>) -> SingletonImage<U,A,B,H,q,fa,fb,x>:
  match result:
    case (z,path):
      of_path(U,A,B,H,I,q,key,fa,fb,x,z,path,single,respect,injective)

# [proof->req~reusable-span-laws~1]
def one(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
    +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, +a: A, +x: U,
    from: Ambient.Equal(A,U,U,fa,Fn.identity(U),a,x), source: Fn.Realizes(H,A,Raw.source(A,B,H,q)), target: Fn.Realizes(H,B,Raw.target(A,B,H,q)), ambient: Fn.Realizes(B,U,fb),
    first: Meaning.TargetMultiplicity(A,B,H,I,q,key,One.range()), second: Meaning.TargetMultiplicity(A,B,H,I,q,key,One.range()),
    respect: Key.Respect(A,B,H,I,q,key), injective: Ambient.Injective(A,U,fa)) -> SingletonImage<U,A,B,H,q,fa,fb,x>:
  finish(U,A,B,H,I,q,key,fa,fb,x,OneSpan.to_single(A,B,H,I,q,key,source,second),respect,injective,
    chosen(U,A,B,H,q,fa,fb,a,x,from,target,ambient,OneSpan.to_total(A,B,H,I,q,key,first)(a)))

# [proof->req~reusable-span-laws~1]
def function(-U: Data, -A: Data, -B: Data, +f: Fn.Code<A,B>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>, +a: A, +x: U,
    from: Ambient.Equal(A,U,U,fa,Fn.identity(U),a,x), live: Fn.Realizes(A,B,f), ambient: Fn.Realizes(B,U,fb), injective: Ambient.Injective(A,U,fa)) ->
    SingletonImage<U,A,B,A,Function.span(A,B,f),fa,fb,x>:
  finish(U,A,B,A,A,Function.span(A,B,f),Fn.identity(A),fa,fb,x,Function.single(A,B,f),i => j => eq => Function.respect(A,B,f,i,j,eq),injective,
    chosen(U,A,B,A,Function.span(A,B,f),fa,fb,a,x,from,live,ambient,(a,{==})))
