import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../family/Family.bend as Family
import ../support/Core.bend as Key
import ../isomorphism/Iso.bend as Iso
import ../bagkeys/Fiber.bend as Fiber
import ../pathpredicates/Inverse.bend as Inverse
import ../signature/Vocabulary.bend as Vocabulary
import ./Finite.bend as Finite
import ./Batch.bend as Batch
import ./BatchedIso.bend as BatchedIso
import ./Range.bend as Range
import ./Meaning.bend as Meaning

# Distinct reachable values use target values as keys on the same live fibers.
# They agree with link identities only under set-valuedness.
# [impl->req~span-set-valuedness~1]
def values(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A) -> Fn.Code<Family.Fiber<A,B,H,q,a>,B>:
  Fiber.key(A,B,H,B,q,Raw.target(A,B,H,q),a)

def original_ends(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A,
                    +x: Family.Fiber<A,B,H,q,a>, +y: Family.Fiber<A,B,H,q,a>,
                    target: Key.Same(Family.Fiber<A,B,H,q,a>,B,values(A,B,H,q,a),x,y)) ->
    Ends.Ends<A,B,H,H,q,q,Family.index(A,B,H,q,a,x),Family.index(A,B,H,q,a,y)>:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      match x y:
        case Family.Fiber{h,owned} Family.Fiber{k,owned2}:
          Ends.Ends{Equal.trans(A,s(h),a,s(k),owned,Equal.sym(A,s(k),a,owned2)),target}

# [proof->req~span-set-valuedness~1]
def values_to_keys(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, -a: A,
                     set: Key.Injective(A,B,H,I,q,fi), +x: Family.Fiber<A,B,H,q,a>, +y: Family.Fiber<A,B,H,q,a>,
                     same: Key.Same(Family.Fiber<A,B,H,q,a>,B,values(A,B,H,q,a),x,y)) -> Key.Same(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,fi,a),x,y):
  Fiber.same_backward(A,B,H,I,q,fi,a,x,y,set(Family.index(A,B,H,q,a,x),Family.index(A,B,H,q,a,y),original_ends(A,B,H,q,a,x,y,same)))

def keys_target(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A,
                  -x: Family.Fiber<A,B,H,q,a>, -y: Family.Fiber<A,B,H,q,a>,
                  ends: Ends.Ends<A,B,H,H,q,q,Family.index(A,B,H,q,a,x),Family.index(A,B,H,q,a,y)>) -> Key.Same(Family.Fiber<A,B,H,q,a>,B,values(A,B,H,q,a),x,y):
  match q:
    case Raw.Code{s,Fn.Code{t}}:
      match ends:
        case Ends.Ends{source,target}:
          target

# [proof->req~span-set-valuedness~1]
def keys_to_values(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, -a: A,
                     respect: Key.Respect(A,B,H,I,q,fi), +x: Family.Fiber<A,B,H,q,a>, +y: Family.Fiber<A,B,H,q,a>,
                     same: Key.Same(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,fi,a),x,y)) -> Key.Same(Family.Fiber<A,B,H,q,a>,B,values(A,B,H,q,a),x,y):
  keys_target(A,B,H,q,a,x,y,respect(Family.index(A,B,H,q,a,x),Family.index(A,B,H,q,a,y),Fiber.same_forward(A,B,H,I,q,fi,a,x,y,same)))

def relation(-H: Data) -> Iso.Code<H,H>:
  Iso.Code{x => y => Unit}

def reflexive_related(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +n: Nat, +xs: Finite.Vec(H,n)) ->
    Batch.Related(A,B,H,H,q,q,relation(H),n,xs,xs):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{Iso.Rel{Iso.Witness{Unit{}},Ends.ends_refl(A,B,H,q,x)},reflexive_related(A,B,H,q,p,xt)}

def move_values(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A,
                  -x: Family.Fiber<A,B,H,q,a>, -x2: Family.Fiber<A,B,H,q,a>, -y: Family.Fiber<A,B,H,q,a>, -y2: Family.Fiber<A,B,H,q,a>,
                  same: Key.Same(Family.Fiber<A,B,H,q,a>,B,values(A,B,H,q,a),x,x2),
                  first: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,H,q,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,H,q,a),relation(Family.Fiber<A,B,H,q,a>),x,y>,
                  second: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,H,q,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,H,q,a),relation(Family.Fiber<A,B,H,q,a>),x2,y2>) ->
    Key.Same(Family.Fiber<A,B,H,q,a>,B,values(A,B,H,q,a),y,y2):
  match q:
    case Raw.Code{s,Fn.Code{t}}:
      match first second:
        case Iso.Rel{core,Ends.Ends{es,et}} Iso.Rel{core2,Ends.Ends{es2,et2}}:
          Equal.trans(B,t(Family.index(A,B,H,q,a,y)),t(Family.index(A,B,H,q,a,x)),t(Family.index(A,B,H,q,a,y2)),
            Equal.sym(B,t(Family.index(A,B,H,q,a,x)),t(Family.index(A,B,H,q,a,y)),et),
            Equal.trans(B,t(Family.index(A,B,H,q,a,x)),t(Family.index(A,B,H,q,a,x2)),t(Family.index(A,B,H,q,a,y2)),same,et2))

def pull_values(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A,
                  -x: Family.Fiber<A,B,H,q,a>, -x2: Family.Fiber<A,B,H,q,a>, -y: Family.Fiber<A,B,H,q,a>, -y2: Family.Fiber<A,B,H,q,a>,
                  same: Key.Same(Family.Fiber<A,B,H,q,a>,B,values(A,B,H,q,a),y,y2),
                  first: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,H,q,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,H,q,a),relation(Family.Fiber<A,B,H,q,a>),x,y>,
                  second: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,H,q,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,H,q,a),relation(Family.Fiber<A,B,H,q,a>),x2,y2>) ->
    Key.Same(Family.Fiber<A,B,H,q,a>,B,values(A,B,H,q,a),x,x2):
  match q:
    case Raw.Code{s,Fn.Code{t}}:
      match first second:
        case Iso.Rel{core,Ends.Ends{es,et}} Iso.Rel{core2,Ends.Ends{es2,et2}}:
          Equal.trans(B,t(Family.index(A,B,H,q,a,x)),t(Family.index(A,B,H,q,a,y)),t(Family.index(A,B,H,q,a,x2)),et,
            Equal.trans(B,t(Family.index(A,B,H,q,a,y)),t(Family.index(A,B,H,q,a,y2)),t(Family.index(A,B,H,q,a,x2)),same,
              Equal.sym(B,t(Family.index(A,B,H,q,a,x2)),t(Family.index(A,B,H,q,a,y2)),et2)))

# [proof->req~span-set-valuedness~1]
# [proof->req~predicate-multiplicity~1]
def iso(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, -a: A,
          respect: Key.Respect(A,B,H,I,q,fi), set: Key.Injective(A,B,H,I,q,fi)) ->
    BatchedIso.Iso<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,H,q,a>,I,B,Fiber.span(A,B,H,q,a),Fiber.span(A,B,H,q,a),Fiber.key(A,B,H,I,q,fi,a),values(A,B,H,q,a)>:
  BatchedIso.Iso{relation(Family.Fiber<A,B,H,q,a>),
    n => xs => (xs,reflexive_related(Unit,B,Family.Fiber<A,B,H,q,a>,Fiber.span(A,B,H,q,a),n,xs)),
    n => xs => (xs,reflexive_related(Unit,B,Family.Fiber<A,B,H,q,a>,Fiber.span(A,B,H,q,a),n,xs)),
    x => x2 => y => y2 => same => first => second => move_values(A,B,H,q,a,x,x2,y,y2,keys_to_values(A,B,H,I,q,fi,a,respect,x,x2,same),first,second),
    x => x2 => y => y2 => same => first => second => values_to_keys(A,B,H,I,q,fi,a,set,x,x2,pull_values(A,B,H,q,a,x,x2,y,y2,same,first,second))}

def TargetDistinct(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +range: Vocabulary.Range) -> Type:
  @+a: A -> Range.InRange(Family.Fiber<A,B,H,q,a>,B,values(A,B,H,q,a),range)

# The two copies supply the independent lower and upper embedding laws.
# [proof->req~predicate-multiplicity~1]
# [proof->req~span-set-valuedness~1]
def target_forward(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, +range: Vocabulary.Range,
                     respect1: Key.Respect(A,B,H,I,q,fi), set1: Key.Injective(A,B,H,I,q,fi),
                     respect2: Key.Respect(A,B,H,I,q,fi), set2: Key.Injective(A,B,H,I,q,fi),
                     multiplicity: Meaning.TargetMultiplicity(A,B,H,I,q,fi,range)) -> TargetDistinct(A,B,H,q,range):
  a => Range.iso_forward(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,H,q,a>,I,B,Fiber.span(A,B,H,q,a),Fiber.span(A,B,H,q,a),
    Fiber.key(A,B,H,I,q,fi,a),values(A,B,H,q,a),range,iso(A,B,H,I,q,fi,a,respect1,set1),iso(A,B,H,I,q,fi,a,respect2,set2),multiplicity(a))

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-set-valuedness~1]
def target_backward(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, +range: Vocabulary.Range,
                      respect1: Key.Respect(A,B,H,I,q,fi), set1: Key.Injective(A,B,H,I,q,fi),
                      respect2: Key.Respect(A,B,H,I,q,fi), set2: Key.Injective(A,B,H,I,q,fi),
                      multiplicity: TargetDistinct(A,B,H,q,range)) -> Meaning.TargetMultiplicity(A,B,H,I,q,fi,range):
  a => Range.iso_backward(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,H,q,a>,I,B,Fiber.span(A,B,H,q,a),Fiber.span(A,B,H,q,a),
    Fiber.key(A,B,H,I,q,fi,a),values(A,B,H,q,a),range,iso(A,B,H,I,q,fi,a,respect1,set1),iso(A,B,H,I,q,fi,a,respect2,set2),multiplicity(a))

def inverse_respect(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>,
                      respect: Key.Respect(A,B,H,I,q,fi)) -> Key.Respect(B,A,H,I,Raw.inverse(A,B,H,q),fi):
  x => y => same => Inverse.swap_ends(A,B,H,H,q,q,x,y,respect(x,y,same))

def inverse_set(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>,
                  set: Key.Injective(A,B,H,I,q,fi)) -> Key.Injective(B,A,H,I,Raw.inverse(A,B,H,q),fi):
  match q:
    case Raw.Code{s,t}:
      x => y => ends => set(x,y,Inverse.swap_ends(B,A,H,H,Raw.inverse(A,B,H,q),Raw.inverse(A,B,H,q),x,y,ends))

def SourceDistinct(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +range: Vocabulary.Range) -> Type:
  TargetDistinct(B,A,H,Raw.inverse(A,B,H,q),range)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-set-valuedness~1]
def source_forward(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, +range: Vocabulary.Range,
                     respect1: Key.Respect(A,B,H,I,q,fi), set1: Key.Injective(A,B,H,I,q,fi),
                     respect2: Key.Respect(A,B,H,I,q,fi), set2: Key.Injective(A,B,H,I,q,fi),
                     multiplicity: Meaning.SourceMultiplicity(A,B,H,I,q,fi,range)) -> SourceDistinct(A,B,H,q,range):
  target_forward(B,A,H,I,Raw.inverse(A,B,H,q),fi,range,inverse_respect(A,B,H,I,q,fi,respect1),inverse_set(A,B,H,I,q,fi,set1),
    inverse_respect(A,B,H,I,q,fi,respect2),inverse_set(A,B,H,I,q,fi,set2),multiplicity)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-set-valuedness~1]
def source_backward(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, +range: Vocabulary.Range,
                      respect1: Key.Respect(A,B,H,I,q,fi), set1: Key.Injective(A,B,H,I,q,fi),
                      respect2: Key.Respect(A,B,H,I,q,fi), set2: Key.Injective(A,B,H,I,q,fi),
                      multiplicity: SourceDistinct(A,B,H,q,range)) -> Meaning.SourceMultiplicity(A,B,H,I,q,fi,range):
  target_backward(B,A,H,I,Raw.inverse(A,B,H,q),fi,range,inverse_respect(A,B,H,I,q,fi,respect1),inverse_set(A,B,H,I,q,fi,set1),
    inverse_respect(A,B,H,I,q,fi,respect2),inverse_set(A,B,H,I,q,fi,set2),multiplicity)
