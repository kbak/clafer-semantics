import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../family/Family.bend as Family
import ../isomorphism/Iso.bend as Iso
import ../support/Core.bend as Key
import ../bagkeys/Fiber.bend as Fiber
import ./Finite.bend as Finite
import ./Batch.bend as Batch
import ./BatchedIso.bend as BatchedIso
import ./FiberLift.bend as FiberLift

def span(-B: Data, -H: Data, target: Fn.Code<H,B>) -> Raw.Code<Unit,B,H>:
  Raw.Code{Fn.Code{x => Unit{}},target}

def relation(-B: Data, -H: Data, -target: Fn.Code<H,B>) -> Iso.Code<H,Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>>:
  Iso.Code{x => y => {x == Family.index(Unit,B,H,span(B,H,target),Unit{},y) : H}}

def wrap(-B: Data, -H: Data, -target: Fn.Code<H,B>, +n: Nat, xs: Finite.Vec(H,n)) -> Finite.Vec(Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>,n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{Family.Fiber{x,{==}},wrap(B,H,target,p,xt)}

def forth_head(-B: Data, -H: Data, +target: Fn.Code<H,B>, +x: H) ->
    Iso.Rel<Unit,B,H,Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>,span(B,H,target),Fiber.span(Unit,B,H,span(B,H,target),Unit{}),relation(B,H,target),x,Family.Fiber{x,{==}}>:
  match target:
    case Fn.Code{t}:
      Iso.Rel{Iso.Witness{{==}},Ends.Ends{{==},{==}}}

def back_head(-B: Data, -H: Data, +target: Fn.Code<H,B>, +y: Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>) ->
    Iso.Rel<Unit,B,H,Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>,span(B,H,target),Fiber.span(Unit,B,H,span(B,H,target),Unit{}),relation(B,H,target),Family.index(Unit,B,H,span(B,H,target),Unit{},y),y>:
  match target:
    case Fn.Code{t}:
      Iso.Rel{Iso.Witness{{==}},Ends.Ends{{==},{==}}}

def forth_related(-B: Data, -H: Data, +target: Fn.Code<H,B>, +n: Nat, +xs: Finite.Vec(H,n)) ->
    Batch.Related(Unit,B,H,Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>,span(B,H,target),Fiber.span(Unit,B,H,span(B,H,target),Unit{}),relation(B,H,target),n,xs,wrap(B,H,target,n,xs)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{forth_head(B,H,target,x),forth_related(B,H,target,p,xt)}

def back_related(-B: Data, -H: Data, +target: Fn.Code<H,B>, +n: Nat, +ys: Finite.Vec(Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>,n)) ->
    Batch.Related(Unit,B,H,Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>,span(B,H,target),Fiber.span(Unit,B,H,span(B,H,target),Unit{}),relation(B,H,target),n,
      FiberLift.indices(Unit,B,H,span(B,H,target),Unit{},n,ys),ys):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          Finite.Cell{back_head(B,H,target,y),back_related(B,H,target,p,yt)}

def key_out(-B: Data, -H: Data, -I: Data, +target: Fn.Code<H,B>, +key: Fn.Code<H,I>, -x: H, -x2: H,
              -y: Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>, -y2: Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>,
              same: Key.Same(H,I,key,x,x2),
              first: Iso.Rel<Unit,B,H,Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>,span(B,H,target),Fiber.span(Unit,B,H,span(B,H,target),Unit{}),relation(B,H,target),x,y>,
              second: Iso.Rel<Unit,B,H,Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>,span(B,H,target),Fiber.span(Unit,B,H,span(B,H,target),Unit{}),relation(B,H,target),x2,y2>) ->
    Key.Same(Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>,I,Fiber.key(Unit,B,H,I,span(B,H,target),key,Unit{}),y,y2):
  match key:
    case Fn.Code{f}:
      match first second:
        case Iso.Rel{Iso.Witness{xy},ends} Iso.Rel{Iso.Witness{x2y2},ends2}:
          Equal.trans(I,f(Family.index(Unit,B,H,span(B,H,target),Unit{},y)),f(x),f(Family.index(Unit,B,H,span(B,H,target),Unit{},y2)),
            Equal.sym(I,f(x),f(Family.index(Unit,B,H,span(B,H,target),Unit{},y)),Equal.cong(H,I,f,x,Family.index(Unit,B,H,span(B,H,target),Unit{},y),xy)),
            Equal.trans(I,f(x),f(x2),f(Family.index(Unit,B,H,span(B,H,target),Unit{},y2)),same,Equal.cong(H,I,f,x2,Family.index(Unit,B,H,span(B,H,target),Unit{},y2),x2y2)))

def key_into(-B: Data, -H: Data, -I: Data, +target: Fn.Code<H,B>, +key: Fn.Code<H,I>, -x: H, -x2: H,
               -y: Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>, -y2: Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>,
               same: Key.Same(Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>,I,Fiber.key(Unit,B,H,I,span(B,H,target),key,Unit{}),y,y2),
               first: Iso.Rel<Unit,B,H,Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>,span(B,H,target),Fiber.span(Unit,B,H,span(B,H,target),Unit{}),relation(B,H,target),x,y>,
               second: Iso.Rel<Unit,B,H,Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>,span(B,H,target),Fiber.span(Unit,B,H,span(B,H,target),Unit{}),relation(B,H,target),x2,y2>) -> Key.Same(H,I,key,x,x2):
  match key:
    case Fn.Code{f}:
      match first second:
        case Iso.Rel{Iso.Witness{xy},ends} Iso.Rel{Iso.Witness{x2y2},ends2}:
          Equal.trans(I,f(x),f(Family.index(Unit,B,H,span(B,H,target),Unit{},y)),f(x2),Equal.cong(H,I,f,x,Family.index(Unit,B,H,span(B,H,target),Unit{},y),xy),
            Equal.trans(I,f(Family.index(Unit,B,H,span(B,H,target),Unit{},y)),f(Family.index(Unit,B,H,span(B,H,target),Unit{},y2)),f(x2),same,
              Equal.sym(I,f(x2),f(Family.index(Unit,B,H,span(B,H,target),Unit{},y2)),Equal.cong(H,I,f,x2,Family.index(Unit,B,H,span(B,H,target),Unit{},y2),x2y2))))

# A constant-source span and its unique source fiber have exactly the same links.
# [proof->req~span-family-correspondence~1]
def iso(-B: Data, -H: Data, -I: Data, +target: Fn.Code<H,B>, +key: Fn.Code<H,I>) ->
    BatchedIso.Iso<Unit,B,H,Family.Fiber<Unit,B,H,span(B,H,target),Unit{}>,I,I,span(B,H,target),Fiber.span(Unit,B,H,span(B,H,target),Unit{}),key,Fiber.key(Unit,B,H,I,span(B,H,target),key,Unit{})>:
  BatchedIso.Iso{relation(B,H,target),
    n => xs => (wrap(B,H,target,n,xs),forth_related(B,H,target,n,xs)),
    n => ys => (FiberLift.indices(Unit,B,H,span(B,H,target),Unit{},n,ys),back_related(B,H,target,n,ys)),
    x => x2 => y => y2 => same => first => second => key_out(B,H,I,target,key,x,x2,y,y2,same,first,second),
    x => x2 => y => y2 => same => first => second => key_into(B,H,I,target,key,x,x2,y,y2,same,first,second)}
