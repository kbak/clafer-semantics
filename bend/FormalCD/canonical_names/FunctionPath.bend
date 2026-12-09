import Base
import ./Packet.bend as Source
import ../disciplines/NameSquare.bend as Square
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/support/Core.bend as Key
import ../../DPGraph/functionalkeys/Function.bend as Function
import ../../DPGraph/functionalkeys/Normalize.bend as Normalize
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/pathpredicates/Composition.bend as Composition

def from(-A: Data, -B: Data, -C: Data, +f: Fn.Code<A,B>, +g: Fn.Code<B,C>, +p: Key.Pullback<A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)>) -> Normalize.FromAt(A,C,Key.Pullback<A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)>,Key.composition(A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)),Fn.compose(A,B,C,f,g),p):
  match f g p:
    case Fn.Code{ff} Fn.Code{gg} Key.Pullback{a,b,matching}:
      (a,Ends.Ends{{==},Equal.cong(B,C,gg,b,ff(a),Equal.sym(B,ff(a),b,matching))})

def selected(-A: Data, -B: Data, -C: Data, +f: Fn.Code<A,B>, +g: Fn.Code<B,C>, +a: A, +b: B, same: Fn.At(A,B,f,a,b)) -> Normalize.ToAt(A,C,Key.Pullback<A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)>,Key.composition(A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)),Fn.compose(A,B,C,f,g),a):
  match f g:
    case Fn.Code{ff} Fn.Code{gg}:
      +same: {b == ff(a) : B} = same
      (Key.Pullback{a,b,Equal.sym(B,b,ff(a),same)},Ends.Ends{{==},Equal.cong(B,C,gg,b,ff(a),same)})

def to(-A: Data, -B: Data, -C: Data, +f: Fn.Code<A,B>, +g: Fn.Code<B,C>, +a: A, result: Fn.RealizationAt(A,B,f,a)) -> Normalize.ToAt(A,C,Key.Pullback<A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)>,Key.composition(A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)),Fn.compose(A,B,C,f,g),a):
  match f:
    case Fn.Code{ff}:
      match result:
        case (b,same): selected(A,B,C,f,g,a,b,same)

def single_parts(-A: Data, -B: Data, -ff: A -> B, +a: A, +a2: A, +b: B, +b2: B,
    +same: {a == a2 : A}, matching: {ff(a) == b : B}, matching2: {ff(a2) == b2 : B}) ->
    {Pair.LinkPair{a,b} == Pair.LinkPair{a2,b2} : Pair.LinkPair<A,B>}:
  Pair.ext(A,B,a,a2,b,b2,same,Equal.trans(B,b,ff(a),b2,Equal.sym(B,ff(a),b,matching),
    Equal.trans(B,ff(a),ff(a2),b2,Equal.cong(A,B,ff,a,a2,same),matching2)))

def single(-A: Data, -B: Data, -C: Data, +f: Fn.Code<A,B>, +g: Fn.Code<B,C>, +p: Key.Pullback<A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)>, +z: Key.Pullback<A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)>,
    same: Ends.EqAt(Key.Pullback<A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)>,Key.Pullback<A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)>,A,Raw.source(A,C,Key.Pullback<A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)>,Key.composition(A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g))),Raw.source(A,C,Key.Pullback<A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)>,Key.composition(A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g))),p,z)) ->
    Key.Same(Key.Pullback<A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)>,Pair.LinkPair<A,B>,Key.pullback_key(A,B,C,A,B,A,B,Function.span(A,B,f),Function.span(B,C,g),Fn.identity(A),Fn.identity(B)),p,z):
  match f g p z:
    case Fn.Code{ff} Fn.Code{gg} Key.Pullback{a,b,matching} Key.Pullback{a2,b2,matching2}:
      single_parts(A,B,ff,a,a2,b,b2,same,matching,matching2)

# [proof->req~span-composition~1]
def iso(-A: Data, -B: Data, -C: Data, +f: Fn.Code<A,B>, +g: Fn.Code<B,C>, live1: Fn.Realizes(A,B,f), live2: Fn.Realizes(A,B,f)) ->
    Iso.Iso<A,C,Key.Pullback<A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)>,A,Pair.LinkPair<A,B>,A,Key.composition(A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)),Function.span(A,C,Fn.compose(A,B,C,f,g)),Key.pullback_key(A,B,C,A,B,A,B,Function.span(A,B,f),Function.span(B,C,g),Fn.identity(A),Fn.identity(B)),Fn.identity(A)>:
  Normalize.iso(A,C,Key.Pullback<A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)>,Pair.LinkPair<A,B>,Key.composition(A,B,C,A,B,Function.span(A,B,f),Function.span(B,C,g)),Key.pullback_key(A,B,C,A,B,A,B,Function.span(A,B,f),Function.span(B,C,g),Fn.identity(A),Fn.identity(B)),Fn.compose(A,B,C,f,g),
    Normalize.Certificate{p => z => (from(A,B,C,f,g,p),from(A,B,C,f,g,z)),a => b => (to(A,B,C,f,g,a,live1(a)),to(A,B,C,f,g,b,live2(b)))},
    p => z => same => Key.composite_respects(A,B,C,A,B,A,B,Function.span(A,B,f),Function.span(B,C,g),Fn.identity(A),Fn.identity(B),
      x => y => eq => Function.respect(A,B,f,x,y,eq),x => y => eq => Function.respect(B,C,g,x,y,eq),p,z,same),
    p => z => same => single(A,B,C,f,g,p,z,same))

def trans(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +e: Packet.Edge<U,s,t>, +f: Packet.Edge<U,s,t>, +g: Packet.Edge<U,s,t>,
    first: Square.Same(U,s,t,e,f), second: Square.Same(U,s,t,f,g)) -> Square.Same(U,s,t,e,g):
  match e f g:
    case Packet.Edge{H,I,q,k} Packet.Edge{K,J,r,j} Packet.Edge{M,N,span3,l}:
      Iso.trans(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,K,M,I,J,N,q,r,span3,k,j,l,first,second)

def symm(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +e: Packet.Edge<U,s,t>, +f: Packet.Edge<U,s,t>,
    same: Square.Same(U,s,t,e,f)) -> Square.Same(U,s,t,f,e):
  match e f:
    case Packet.Edge{H,I,q,k} Packet.Edge{K,J,r,j}:
      Iso.symm(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,K,I,J,q,r,k,j,same)

def lift(-U: Data, +s: Vertex.Code<U>, +m: Vertex.Code<U>, +t: Vertex.Code<U>,
    +e: Packet.Edge<U,s,m>, +f: Packet.Edge<U,m,t>, +e2: Packet.Edge<U,s,m>, +f2: Packet.Edge<U,m,t>,
    first: Square.Same(U,s,m,e,e2), second: Square.Same(U,m,t,f,f2)) ->
    Square.Same(U,s,t,Square.compose(U,s,m,t,e,f),Square.compose(U,s,m,t,e2,f2)):
  match e f e2 f2:
    case Packet.Edge{H,I,q,k} Packet.Edge{K,J,r,j} Packet.Edge{H2,I2,q2,k2} Packet.Edge{K2,J2,r2,j2}:
      Composition.lift(Vertex.Carrier(U,s),Vertex.Carrier(U,m),Vertex.Carrier(U,t),H,K,H2,K2,I,J,I2,J2,q,r,q2,r2,k,j,k2,j2,first,second)

# Composition keeps original links up to their represented identity bijection.
# [proof->req~formalcd-metamodel-realization~1]
def function_comp(-U: Data, +s: Vertex.Code<U>, +m: Vertex.Code<U>, +t: Vertex.Code<U>,
    +f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,m)>, +g: Fn.Code<Vertex.Carrier(U,m),Vertex.Carrier(U,t)>,
    live1: Fn.Realizes(Vertex.Carrier(U,s),Vertex.Carrier(U,m),f), live2: Fn.Realizes(Vertex.Carrier(U,s),Vertex.Carrier(U,m),f)) ->
    Square.Same(U,s,t,Square.compose(U,s,m,t,Source.function(U,s,m,f),Source.function(U,m,t,g)),
      Source.function(U,s,t,Fn.compose(Vertex.Carrier(U,s),Vertex.Carrier(U,m),Vertex.Carrier(U,t),f,g))):
  iso(Vertex.Carrier(U,s),Vertex.Carrier(U,m),Vertex.Carrier(U,t),f,g,live1,live2)

# [proof->req~formalcd-metamodel-realization~1]
def function_same(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>,
    +f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t)>, +g: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t)>,
    first: Fn.Same(Vertex.Carrier(U,s),Vertex.Carrier(U,t),f,g), second: Fn.Same(Vertex.Carrier(U,s),Vertex.Carrier(U,t),f,g),
    third: Fn.Same(Vertex.Carrier(U,s),Vertex.Carrier(U,t),f,g), fourth: Fn.Same(Vertex.Carrier(U,s),Vertex.Carrier(U,t),f,g)) ->
    Square.Same(U,s,t,Source.function(U,s,t,f),Source.function(U,s,t,g)):
  match f g:
    case Fn.Code{ff} Fn.Code{gg}:
      Normalize.iso(Vertex.Carrier(U,s),Vertex.Carrier(U,t),Vertex.Carrier(U,s),Vertex.Carrier(U,s),Function.span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),f),Fn.identity(Vertex.Carrier(U,s)),g,
        Normalize.Certificate{a => b => ((a,Ends.Ends{{==},first(a)}),(b,Ends.Ends{{==},second(b)})),
          a => b => ((a,Ends.Ends{{==},third(a)}),(b,Ends.Ends{{==},fourth(b)}))},
        a => b => same => Function.respect(Vertex.Carrier(U,s),Vertex.Carrier(U,t),f,a,b,same),
        Function.single(Vertex.Carrier(U,s),Vertex.Carrier(U,t),f))

# [proof->req~formalcd-metamodel-realization~1]
def three(-U: Data, +s: Vertex.Code<U>, +b: Vertex.Code<U>, +c: Vertex.Code<U>, +t: Vertex.Code<U>,
    +f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,b)>, +g: Fn.Code<Vertex.Carrier(U,b),Vertex.Carrier(U,c)>, +h: Fn.Code<Vertex.Carrier(U,c),Vertex.Carrier(U,t)>,
    f1: Fn.Realizes(Vertex.Carrier(U,s),Vertex.Carrier(U,b),f), f2: Fn.Realizes(Vertex.Carrier(U,s),Vertex.Carrier(U,b),f),
    fg1: Fn.Realizes(Vertex.Carrier(U,s),Vertex.Carrier(U,c),Fn.compose(Vertex.Carrier(U,s),Vertex.Carrier(U,b),Vertex.Carrier(U,c),f,g)),
    fg2: Fn.Realizes(Vertex.Carrier(U,s),Vertex.Carrier(U,c),Fn.compose(Vertex.Carrier(U,s),Vertex.Carrier(U,b),Vertex.Carrier(U,c),f,g))) ->
    Square.Same(U,s,t,
      Square.compose(U,s,c,t,Square.compose(U,s,b,c,Source.function(U,s,b,f),Source.function(U,b,c,g)),Source.function(U,c,t,h)),
      Source.function(U,s,t,Fn.compose(Vertex.Carrier(U,s),Vertex.Carrier(U,c),Vertex.Carrier(U,t),Fn.compose(Vertex.Carrier(U,s),Vertex.Carrier(U,b),Vertex.Carrier(U,c),f,g),h))):
  trans(U,s,t,
    Square.compose(U,s,c,t,Square.compose(U,s,b,c,Source.function(U,s,b,f),Source.function(U,b,c,g)),Source.function(U,c,t,h)),
    Square.compose(U,s,c,t,Source.function(U,s,c,Fn.compose(Vertex.Carrier(U,s),Vertex.Carrier(U,b),Vertex.Carrier(U,c),f,g)),Source.function(U,c,t,h)),
    Source.function(U,s,t,Fn.compose(Vertex.Carrier(U,s),Vertex.Carrier(U,c),Vertex.Carrier(U,t),Fn.compose(Vertex.Carrier(U,s),Vertex.Carrier(U,b),Vertex.Carrier(U,c),f,g),h)),
    lift(U,s,c,t,Square.compose(U,s,b,c,Source.function(U,s,b,f),Source.function(U,b,c,g)),Source.function(U,c,t,h),
      Source.function(U,s,c,Fn.compose(Vertex.Carrier(U,s),Vertex.Carrier(U,b),Vertex.Carrier(U,c),f,g)),Source.function(U,c,t,h),
      function_comp(U,s,b,c,f,g,f1,f2),Square.refl(U,c,t,Source.function(U,c,t,h))),
    function_comp(U,s,c,t,Fn.compose(Vertex.Carrier(U,s),Vertex.Carrier(U,b),Vertex.Carrier(U,c),f,g),h,fg1,fg2))
