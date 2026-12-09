import Base

# SoSyM Table 3/A.1: source-fiber multiplicity and the unary mapping laws.
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../support/Core.bend as Key
import ../predicates/Unary.bend as Unary
import ../family/Family.bend as Family
import ../bagkeys/Fiber.bend as Fiber
import ../multiplicity/Meaning.bend as Meaning
import ../functionalkeys/Function.bend as Function
import ./One.bend as One

# Independent projections consume one proof of the same exact-one predicate.
# [proof->req~reusable-span-laws~1]
def to_total(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>,
               one: Meaning.TargetMultiplicity(A,B,H,I,q,key,One.range())) -> Unary.Total(A,B,H,q):
  Unary.total_of_fibers(A,B,H,q,a => One.to_inhabited(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),one(a)))

# [proof->req~reusable-span-laws~1]
def to_single(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>,
                source: Fn.Realizes(H,A,Raw.source(A,B,H,q)), one: Meaning.TargetMultiplicity(A,B,H,I,q,key,One.range())) -> Unary.SingleValued(A,B,H,I,q,key):
  Unary.single_of_fibers(A,B,H,I,q,key,source,a => x => y => Fiber.same_forward(A,B,H,I,q,key,a,x,y,
    One.to_single(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),one(a))(x,y)))

# [proof->req~reusable-span-laws~1]
def of_total_single(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>,
                      total: Unary.Total(A,B,H,q), single: Unary.SingleValued(A,B,H,I,q,key)) -> Meaning.TargetMultiplicity(A,B,H,I,q,key,One.range()):
  a => One.of_inhabited_single(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),Unary.total_to_fibers_at(A,B,H,q,a,total(a)),
    x => y => Fiber.same_backward(A,B,H,I,q,key,a,x,y,Unary.single_to_fibers(A,B,H,I,q,key,single)(a,x,y)))

# A function has one original link per argument, regardless of repeated values.
# [proof->req~reusable-span-laws~1]
def function_one(-A: Data, -B: Data, +f: Fn.Code<A,B>) -> Meaning.TargetMultiplicity(A,B,A,A,Function.span(A,B,f),Fn.identity(A),One.range()):
  of_total_single(A,B,A,A,Function.span(A,B,f),Fn.identity(A),Function.total(A,B,f),Function.single(A,B,f))
