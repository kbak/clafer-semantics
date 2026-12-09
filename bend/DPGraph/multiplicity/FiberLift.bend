import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../family/Family.bend as Family
import ../isomorphism/Iso.bend as Iso
import ../bagkeys/Fiber.bend as Fiber
import ../bagkeys/Lift.bend as Lift
import ./Finite.bend as Finite
import ./Batch.bend as Batch
import ./BatchedIso.bend as BatchedIso

def indices(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -a: A,
              n: Nat, xs: Finite.Vec(Family.Fiber<A,B,H,q,a>,n)) -> Finite.Vec(H,n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{Family.index(A,B,H,q,a,x),indices(A,B,H,q,a,p,xt)}

def forward_join(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -original: Iso.Code<H,K>, -a: A,
                   -p: Nat, -x: Family.Fiber<A,B,H,q,a>, -xt: Finite.Vec(Family.Fiber<A,B,H,q,a>,p),
                   head: Iso.ForwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),x),
                   tail: Batch.ForwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),p,xt)) ->
    Batch.ForwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),1n+p,Finite.Cell{x,xt}):
  match head:
    case (y,rel):
      match tail:
        case (yt,rest):
          (Finite.Cell{y,yt},Finite.Cell{rel,rest})

def backward_join(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -original: Iso.Code<H,K>, -a: A,
                    -p: Nat, -y: Family.Fiber<A,B,K,r,a>, -yt: Finite.Vec(Family.Fiber<A,B,K,r,a>,p),
                    head: Iso.BackwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),y),
                    tail: Batch.BackwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),p,yt)) ->
    Batch.BackwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),1n+p,Finite.Cell{y,yt}):
  match head:
    case (x,rel):
      match tail:
        case (xt,rest):
          (Finite.Cell{x,xt},Finite.Cell{rel,rest})

def forward_vector(-A: Data, -B: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +original: Iso.Code<H,K>, -a: A,
                     +n: Nat, +xs: Finite.Vec(Family.Fiber<A,B,H,q,a>,n), +ys: Finite.Vec(K,n),
                     rels: Batch.Related(A,B,H,K,q,r,original,n,indices(A,B,H,q,a,n,xs),ys)) ->
    Batch.ForwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),n,xs):
  match n:
    case 0n:
      (Unit{},Unit{})
    case 1n+p:
      match xs ys:
        case Finite.Cell{x,xt} Finite.Cell{y,yt}:
          match rels:
            case Finite.Cell{rel,rest}:
              forward_join(A,B,H,K,q,r,original,a,p,x,xt,Lift.forward_at(A,B,H,K,q,r,original,a,x,y,rel),forward_vector(A,B,H,K,q,r,original,a,p,xt,yt,rest))

def backward_vector(-A: Data, -B: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +original: Iso.Code<H,K>, -a: A,
                      +n: Nat, +xs: Finite.Vec(H,n), +ys: Finite.Vec(Family.Fiber<A,B,K,r,a>,n),
                      rels: Batch.Related(A,B,H,K,q,r,original,n,xs,indices(A,B,K,r,a,n,ys))) ->
    Batch.BackwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),n,ys):
  match n:
    case 0n:
      (Unit{},Unit{})
    case 1n+p:
      match xs ys:
        case Finite.Cell{x,xt} Finite.Cell{y,yt}:
          match rels:
            case Finite.Cell{rel,rest}:
              backward_join(A,B,H,K,q,r,original,a,p,y,yt,Lift.backward_at(A,B,H,K,q,r,original,a,x,y,rel),backward_vector(A,B,H,K,q,r,original,a,p,xt,yt,rest))

def forward_finish(-A: Data, -B: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +original: Iso.Code<H,K>, -a: A,
                     +n: Nat, +xs: Finite.Vec(Family.Fiber<A,B,H,q,a>,n),
                     result: Batch.ForwardAt(A,B,H,K,q,r,original,n,indices(A,B,H,q,a,n,xs))) ->
    Batch.ForwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),n,xs):
  match result:
    case (ys,rels):
      forward_vector(A,B,H,K,q,r,original,a,n,xs,ys,rels)

def backward_finish(-A: Data, -B: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +original: Iso.Code<H,K>, -a: A,
                      +n: Nat, +ys: Finite.Vec(Family.Fiber<A,B,K,r,a>,n),
                      result: Batch.BackwardAt(A,B,H,K,q,r,original,n,indices(A,B,K,r,a,n,ys))) ->
    Batch.BackwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),n,ys):
  match result:
    case (xs,rels):
      backward_vector(A,B,H,K,q,r,original,a,n,xs,ys,rels)

# The same owned action works for every finite batch, without restricting fibers.
# [proof->req~span-family-correspondence~1]
def lift(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
           +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -a: A,
           e: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>) ->
    BatchedIso.Iso<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,I,J,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Fiber.key(A,B,H,I,q,fi,a),Fiber.key(A,B,K,J,r,gi,a)>:
  match e:
    case BatchedIso.Iso{original,forth,back,preserves,reflects}:
      BatchedIso.Iso{Lift.relation(A,B,H,K,q,r,original,a),
        n => xs => forward_finish(A,B,H,K,q,r,original,a,n,xs,forth(n,indices(A,B,H,q,a,n,xs))),
        n => ys => backward_finish(A,B,H,K,q,r,original,a,n,ys,back(n,indices(A,B,K,r,a,n,ys))),
        x => x2 => y => y2 => same => first => second => Lift.out(A,B,H,K,I,J,q,r,fi,gi,original,a,preserves,x,x2,y,y2,same,first,second),
        x => x2 => y => y2 => same => first => second => Lift.into(A,B,H,K,I,J,q,r,fi,gi,original,a,reflects,x,x2,y,y2,same,first,second)}
