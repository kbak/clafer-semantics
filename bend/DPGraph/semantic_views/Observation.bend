import Base
import ./Span.bend as Span
import ./Realization.bend as Realization
import ./Arrow.bend as Arrow
import ../ambient/Arrow.bend as RawArrow
import ../ambient/Vertex.bend as Vertex
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw

def ends_equal(-U: Data,-s: U,-s2: U,-t: U,-t2: U,source: {s == s2 : U},target: {t == t2 : U}) ->
    {Span.Ends{s,t} == Span.Ends{s2,t2} : Span.Ends<U>}:
  Equal.trans(Span.Ends<U>,Span.Ends{s,t},Span.Ends{s2,t},Span.Ends{s2,t2},
    Equal.cong(U,Span.Ends<U>,x => Span.Ends{x,t},s,s2,source),
    Equal.cong(U,Span.Ends<U>,x => Span.Ends{s2,x},t,t2,target))

def pair_at(-H: Data,-U: Data,-s: H -> U,-t: H -> U,-x: H,
    left: &a: U -> {a == s(x) : U},right: &b: U -> {b == t(x) : U}) ->
    &ends: Span.Ends<U> -> {ends == Span.Ends{s(x),t(x)} : Span.Ends<U>}:
  match left:
    case (a,sa):
      match right:
        case (b,tb): (Span.Ends{a,b},ends_equal(U,a,s(x),b,t(x),sa,tb))

def pair_live(-H: Data,-U: Data,+s: Fn.Code<H,U>,+t: Fn.Code<H,U>,left: Fn.Realizes(H,U,s),right: Fn.Realizes(H,U,t)) ->
    Fn.Realizes(H,Span.Ends<U>,Realization.pair(H,U,s,t)):
  match s t:
    case Fn.Code{f} Fn.Code{g}: x => pair_at(H,U,f,g,x,left(x),right(x))

def raw_live(-U: Data,+raw: RawArrow.Code<U>,valid: RawArrow.Valid(U,raw)) ->
    Fn.Realizes(RawArrow.Head(U,raw),Span.Ends<U>,Realization.endpoints(U,raw)):
  match raw:
    case RawArrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{sf},Fn.Code{tf}},key}:
      match valid:
        case (((sl,si),(tl,ti)),((s,t),(keys,respect))):
          pair_live(RawArrow.Head(U,raw),U,Realization.source(U,raw),Realization.target(U,raw),
            Fn.realize_compose(RawArrow.Head(U,raw),Vertex.Carrier(U,RawArrow.source(U,raw)),U,
              Raw.source(Vertex.Carrier(U,RawArrow.source(U,raw)),Vertex.Carrier(U,RawArrow.target(U,raw)),RawArrow.Head(U,raw),RawArrow.span(U,raw)),Vertex.embedding(U,RawArrow.source(U,raw)),s,sl),
            Fn.realize_compose(RawArrow.Head(U,raw),Vertex.Carrier(U,RawArrow.target(U,raw)),U,
              Raw.target(Vertex.Carrier(U,RawArrow.source(U,raw)),Vertex.Carrier(U,RawArrow.target(U,raw)),RawArrow.Head(U,raw),RawArrow.span(U,raw)),Vertex.embedding(U,RawArrow.target(U,raw)),t,tl))

def cover_finish(-H: Data,-L: Data,-U: Data,-map: H -> L,-before: H -> Span.Ends<U>,-after: L -> Span.Ends<U>,
    -h: L,+x: H,+at: {h == map(x) : L},equal: {before(x) == after(map(x)) : Span.Ends<U>},
    observed: &ends: Span.Ends<U> -> {ends == before(x) : Span.Ends<U>}) ->
    &ends: Span.Ends<U> -> {ends == after(h) : Span.Ends<U>}:
  match observed:
    case (ends,same):
      (ends,Equal.trans(Span.Ends<U>,ends,before(x),after(h),same,
        Equal.trans(Span.Ends<U>,before(x),after(map(x)),after(h),equal,
          Equal.cong(L,Span.Ends<U>,after,map(x),h,Equal.sym(L,h,map(x),at)))))

def cover_at(-H: Data,-L: Data,-U: Data,-map: H -> L,-before: H -> Span.Ends<U>,-after: L -> Span.Ends<U>,
    -h: L,cover: &x: H -> {h == map(x) : L},live: @+x: H -> (&ends: Span.Ends<U> -> {ends == before(x) : Span.Ends<U>}),
    equal: @+x: H -> {before(x) == after(map(x)) : Span.Ends<U>}) ->
    &ends: Span.Ends<U> -> {ends == after(h) : Span.Ends<U>}:
  match cover:
    case (x,at):
      +x: H = x
      cover_finish(H,L,U,map,before,after,h,x,at,equal(x),live(x))

def via_cover(-H: Data,-L: Data,-U: Data,+map: Fn.Code<H,L>,+before: Fn.Code<H,Span.Ends<U>>,+after: Fn.Code<L,Span.Ends<U>>,
    cover: @+h: L -> (&x: H -> Fn.At(H,L,map,x,h)),live: Fn.Realizes(H,Span.Ends<U>,before),
    equal: Fn.Same(H,Span.Ends<U>,before,Fn.compose(H,L,Span.Ends<U>,map,after))) -> Fn.Realizes(L,Span.Ends<U>,after):
  match map before after:
    case Fn.Code{f} Fn.Code{g} Fn.Code{k}: h => cover_at(H,L,U,f,g,k,h,cover(h),live,equal)

# Designated endpoints are returned live through an actual support witness.
# No erased function or dead membership evidence is promoted to a value.
# [proof->req~span-representation~1]
def live(-U: Data,+code: Arrow.Code<U>,valid: Arrow.Valid(U,code)) -> Span.Live(U,Arrow.span(U,code)):
  match valid:
    case (raw,Realization.Valid{values,cover,forward,backward,endpoints}):
      via_cover(RawArrow.Head(U,Arrow.raw(U,code)),Span.Head(U,Arrow.span(U,code)),U,
        Arrow.realize(U,code),Realization.endpoints(U,Arrow.raw(U,code)),Span.endpoints(U,Arrow.span(U,code)),
        cover,raw_live(U,Arrow.raw(U,code),raw),endpoints)
