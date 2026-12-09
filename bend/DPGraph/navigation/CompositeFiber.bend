import Base

# SoSyM B.2.1 and accepted Q1: compose original links before reducing.
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair
import ../support/Core.bend as Key
import ../family/Family.bend as Family
import ../bagkeys/Fiber.bend as Fiber
import ../predicates/Unary.bend as Unary
import ../isomorphism/Iso.bend as Iso
import ../multiplicity/Finite.bend as Finite
import ../multiplicity/Batch.bend as Batch
import ../multiplicity/BatchedIso.bend as BatchedIso
import ../multiplicity/Embedding.bend as Embedding
import ../multiplicity/Range.bend as Range
import ../multiplicity/Meaning.bend as Meaning
import ../signature/Vocabulary.bend as Vocabulary

# Source fibers retain both component identities; projection keeps the first.
def relation(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>, -a: A) -> Iso.Code<Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>,Family.Fiber<A,B,H,q,a>>:
  Iso.Code{x => y => {Key.first(A,B,C,H,K,q,r,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x)) == Family.index(A,B,H,q,a,y) : H}}

def owned_projection(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, -a: A, -p: Key.Pullback<A,B,C,H,K,q,r>, owned: Family.Member(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,p)) -> Family.Member(A,B,H,q,a,Key.first(A,B,C,H,K,q,r,p)):
  match q r:
    case Raw.Code{Fn.Code{qs},qt} Raw.Code{rs,Fn.Code{rt}}:
      owned

def project_at(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, -a: A, +p: Key.Pullback<A,B,C,H,K,q,r>, owned: Family.Member(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,p)) -> Family.Fiber<A,B,H,q,a>:
  Family.Fiber{Key.first(A,B,C,H,K,q,r,p),owned_projection(A,B,C,H,K,q,r,a,p,owned)}

def project(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, -a: A, x: Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>) -> Family.Fiber<A,B,H,q,a>:
  match x:
    case Family.Fiber{p,owned}:
      project_at(A,B,C,H,K,q,r,a,p,owned)

def projected(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, -a: A, +x: Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>) ->
    {Key.first(A,B,C,H,K,q,r,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x)) == Family.index(A,B,H,q,a,project(A,B,C,H,K,q,r,a,x)) : H}:
  match x:
    case Family.Fiber{p,owned}:
      {==}

def projects(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, -a: A, n: Nat, xs: Finite.Vec(Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>,n)) -> Finite.Vec(Family.Fiber<A,B,H,q,a>,n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{project(A,B,C,H,K,q,r,a,x),projects(A,B,C,H,K,q,r,a,p,xt)}

def forward_related(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, -a: A, +n: Nat, +xs: Finite.Vec(Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>,n)) ->
    Batch.Related(Unit,Unit,Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>,Family.Fiber<A,B,H,q,a>,Embedding.point(Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>),Embedding.point(Family.Fiber<A,B,H,q,a>),relation(A,B,C,H,K,q,r,a),n,xs,projects(A,B,C,H,K,q,r,a,n,xs)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{Iso.Rel{Iso.Witness{projected(A,B,C,H,K,q,r,a,x)},Ends.Ends{{==},{==}}},forward_related(A,B,C,H,K,q,r,a,p,xt)}

# The package retains global Total(r); extension alone covers reachable targets.
# Its batch witnesses are ordinary choices for that same fixed total law.
# [impl->req~reusable-span-laws~1]
def Extensions(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>) -> Type:
  @+a: A -> Batch.Back(Unit,Unit,Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>,Family.Fiber<A,B,H,q,a>,Embedding.point(Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>),Embedding.point(Family.Fiber<A,B,H,q,a>),relation(A,B,C,H,K,q,r,a))

def replace_key(-H: Data, -I: Data, +key: Fn.Code<H,I>, -x: H, -x2: H, -y: H, -y2: H,
    first: {x == y : H}, second: {x2 == y2 : H}, same: Key.Same(H,I,key,x,x2)) -> Key.Same(H,I,key,y,y2):
  match key:
    case Fn.Code{f}:
      Equal.trans(I,f(y),f(x),f(y2),Equal.sym(I,f(x),f(y),Equal.cong(H,I,f,x,y,first)),Equal.trans(I,f(x),f(x2),f(y2),same,Equal.cong(H,I,f,x2,y2,second)))

def component_keys(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +p: Key.Pullback<A,B,C,H,K,q,r>, +p2: Key.Pullback<A,B,C,H,K,q,r>,
    respect: Key.Respect(A,B,H,I,q,fi), single: Unary.SingleValued(B,C,K,J,r,gi),
    +same: Key.Same(H,I,fi,Key.first(A,B,C,H,K,q,r,p),Key.first(A,B,C,H,K,q,r,p2))) -> Key.Same(Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),p,p2):
  match q r p p2:
    case Raw.Code{qs,Fn.Code{qt}} Raw.Code{Fn.Code{rs},rt} Key.Pullback{h,k,m} Key.Pullback{h2,k2,m2}:
      Key.keys_backward(A,B,C,H,K,I,J,q,r,fi,gi,p,p2,same,single(k,k2,
        Equal.trans(B,rs(k),qt(h),rs(k2),Equal.sym(B,qt(h),rs(k),m),
          Equal.trans(B,qt(h),qt(h2),rs(k2),Key.target_ends(A,B,H,q,h,h2,respect(h,h2,same)),m2))))

def out_components(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -a: A, +x: Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>, +x2: Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>, +y: Family.Fiber<A,B,H,q,a>, +y2: Family.Fiber<A,B,H,q,a>,
    xy: {Key.first(A,B,C,H,K,q,r,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x)) == Family.index(A,B,H,q,a,y) : H}, xy2: {Key.first(A,B,C,H,K,q,r,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x2)) == Family.index(A,B,H,q,a,y2) : H},
    components: Key.Same(H,I,fi,Key.first(A,B,C,H,K,q,r,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x)),Key.first(A,B,C,H,K,q,r,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x2))) & Key.Same(K,J,gi,Key.second(A,B,C,H,K,q,r,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x)),Key.second(A,B,C,H,K,q,r,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x2)))) -> Key.Same(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,fi,a),y,y2):
  match components:
    case (left,right):
      Fiber.same_backward(A,B,H,I,q,fi,a,y,y2,replace_key(H,I,fi,Key.first(A,B,C,H,K,q,r,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x)),Key.first(A,B,C,H,K,q,r,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x2)),Family.index(A,B,H,q,a,y),Family.index(A,B,H,q,a,y2),xy,xy2,left))

def out_keys(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -a: A, +x: Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>, +x2: Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>, +y: Family.Fiber<A,B,H,q,a>, +y2: Family.Fiber<A,B,H,q,a>, same: Key.Same(Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>,Pair.LinkPair<I,J>,Fiber.key(A,C,Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Key.composition(A,B,C,H,K,q,r),Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),a),x,x2), first: Iso.Rel<Unit,Unit,Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>,Family.Fiber<A,B,H,q,a>,Embedding.point(Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>),Embedding.point(Family.Fiber<A,B,H,q,a>),relation(A,B,C,H,K,q,r,a),x,y>, second: Iso.Rel<Unit,Unit,Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>,Family.Fiber<A,B,H,q,a>,Embedding.point(Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>),Embedding.point(Family.Fiber<A,B,H,q,a>),relation(A,B,C,H,K,q,r,a),x2,y2>) -> Key.Same(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,fi,a),y,y2):
  match first second:
    case Iso.Rel{Iso.Witness{xy},ends} Iso.Rel{Iso.Witness{xy2},ends2}:
      out_components(A,B,C,H,K,I,J,q,r,fi,gi,a,x,x2,y,y2,xy,xy2,Key.keys_forward(A,B,C,H,K,I,J,q,r,fi,gi,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x),Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x2),Fiber.same_forward(A,C,Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Key.composition(A,B,C,H,K,q,r),Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),a,x,x2,same)))

def into_keys(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -a: A, respect: Key.Respect(A,B,H,I,q,fi), single: Unary.SingleValued(B,C,K,J,r,gi),
    +x: Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>, +x2: Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>, +y: Family.Fiber<A,B,H,q,a>, +y2: Family.Fiber<A,B,H,q,a>, same: Key.Same(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,fi,a),y,y2), first: Iso.Rel<Unit,Unit,Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>,Family.Fiber<A,B,H,q,a>,Embedding.point(Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>),Embedding.point(Family.Fiber<A,B,H,q,a>),relation(A,B,C,H,K,q,r,a),x,y>, second: Iso.Rel<Unit,Unit,Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>,Family.Fiber<A,B,H,q,a>,Embedding.point(Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>),Embedding.point(Family.Fiber<A,B,H,q,a>),relation(A,B,C,H,K,q,r,a),x2,y2>) -> Key.Same(Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>,Pair.LinkPair<I,J>,Fiber.key(A,C,Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Key.composition(A,B,C,H,K,q,r),Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),a),x,x2):
  match first second:
    case Iso.Rel{Iso.Witness{xy},ends} Iso.Rel{Iso.Witness{xy2},ends2}:
      Fiber.same_backward(A,C,Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Key.composition(A,B,C,H,K,q,r),Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),a,x,x2,component_keys(A,B,C,H,K,I,J,q,r,fi,gi,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x),Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x2),respect,single,
        replace_key(H,I,fi,Family.index(A,B,H,q,a,y),Family.index(A,B,H,q,a,y2),Key.first(A,B,C,H,K,q,r,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x)),Key.first(A,B,C,H,K,q,r,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x2)),Equal.sym(H,Key.first(A,B,C,H,K,q,r,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x)),Family.index(A,B,H,q,a,y),xy),Equal.sym(H,Key.first(A,B,C,H,K,q,r,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x2)),Family.index(A,B,H,q,a,y2),xy2),Fiber.same_forward(A,B,H,I,q,fi,a,y,y2,same))))

# Extra resources are live witnesses for consequences of these fixed laws.
# Global totality remains explicit even if some B objects are unreachable from q.
# [impl->req~reusable-span-laws~1]
type Functional<-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -J: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>, -gi: Fn.Code<K,J>> is Type:
  Functional{total: Unary.Total(B,C,K,r), single: Unary.SingleValued(B,C,K,J,r,gi), extensions: Extensions(A,B,C,H,K,q,r)}

# [proof->req~reusable-span-laws~1]
# [proof->req~span-composition~1]
def lift(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +a: A, respect: Key.Respect(A,B,H,I,q,fi), functional: Functional<A,B,C,H,K,J,q,r,gi>) -> BatchedIso.Iso<Unit,Unit,Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>,Family.Fiber<A,B,H,q,a>,Pair.LinkPair<I,J>,I,Embedding.point(Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>),Embedding.point(Family.Fiber<A,B,H,q,a>),Fiber.key(A,C,Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Key.composition(A,B,C,H,K,q,r),Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),a),Fiber.key(A,B,H,I,q,fi,a)>:
  match functional:
    case Functional{total,single,extensions}:
      BatchedIso.Iso{relation(A,B,C,H,K,q,r,a),n => xs => (projects(A,B,C,H,K,q,r,a,n,xs),forward_related(A,B,C,H,K,q,r,a,n,xs)),extensions(a),
        x => x2 => y => y2 => same => first => second => out_keys(A,B,C,H,K,I,J,q,r,fi,gi,a,x,x2,y,y2,same,first,second),
        x => x2 => y => y2 => same => first => second => into_keys(A,B,C,H,K,I,J,q,r,fi,gi,a,respect,single,x,x2,y,y2,same,first,second)}

# Multiplicity transports across the actual first-link fiber equivalence.
# Independent certificates concern the same fixed q/r/key descriptions.
# [proof->req~reusable-span-laws~1]
def multiplicity_forward(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +range: Vocabulary.Range,
    respect1: Key.Respect(A,B,H,I,q,fi), respect2: Key.Respect(A,B,H,I,q,fi),
    first: Functional<A,B,C,H,K,J,q,r,gi>, second: Functional<A,B,C,H,K,J,q,r,gi>,
    bounds: Meaning.TargetMultiplicity(A,C,Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Key.composition(A,B,C,H,K,q,r),Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),range)) -> Meaning.TargetMultiplicity(A,B,H,I,q,fi,range):
  a => Range.iso_forward(Unit,Unit,Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>,Family.Fiber<A,B,H,q,a>,Pair.LinkPair<I,J>,I,Embedding.point(Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>),Embedding.point(Family.Fiber<A,B,H,q,a>),Fiber.key(A,C,Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Key.composition(A,B,C,H,K,q,r),Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),a),Fiber.key(A,B,H,I,q,fi,a),range,lift(A,B,C,H,K,I,J,q,r,fi,gi,a,respect1,first),lift(A,B,C,H,K,I,J,q,r,fi,gi,a,respect2,second),bounds(a))

# [proof->req~reusable-span-laws~1]
def multiplicity_backward(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +range: Vocabulary.Range,
    respect1: Key.Respect(A,B,H,I,q,fi), respect2: Key.Respect(A,B,H,I,q,fi),
    first: Functional<A,B,C,H,K,J,q,r,gi>, second: Functional<A,B,C,H,K,J,q,r,gi>,
    bounds: Meaning.TargetMultiplicity(A,B,H,I,q,fi,range)) -> Meaning.TargetMultiplicity(A,C,Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Key.composition(A,B,C,H,K,q,r),Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),range):
  a => Range.iso_backward(Unit,Unit,Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>,Family.Fiber<A,B,H,q,a>,Pair.LinkPair<I,J>,I,Embedding.point(Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>),Embedding.point(Family.Fiber<A,B,H,q,a>),Fiber.key(A,C,Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Key.composition(A,B,C,H,K,q,r),Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),a),Fiber.key(A,B,H,I,q,fi,a),range,lift(A,B,C,H,K,I,J,q,r,fi,gi,a,respect1,first),lift(A,B,C,H,K,I,J,q,r,fi,gi,a,respect2,second),bounds(a))
