import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../family/Family.bend as Family
import ./BatchedIso.bend as Iso
import ../bagkeys/Fiber.bend as Fiber
import ./FiberLift.bend as Lift
import ../signature/Vocabulary.bend as Vocabulary
import ./Range.bend as Range
import ./Meaning.bend as Meaning

# Two witnesses supply the lower and upper actions without copying affine data.
# [proof->req~predicate-multiplicity~1]
def target_forward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                     +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +range: Vocabulary.Range,
                     first: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, second: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>,
                     multiplicity: Meaning.TargetMultiplicity(A,B,H,I,q,fi,range)) -> Meaning.TargetMultiplicity(A,B,K,J,r,gi,range):
  a => Range.iso_forward(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,I,J,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),
    Fiber.key(A,B,H,I,q,fi,a),Fiber.key(A,B,K,J,r,gi,a),range,Lift.lift(A,B,H,K,I,J,q,r,fi,gi,a,first),Lift.lift(A,B,H,K,I,J,q,r,fi,gi,a,second),multiplicity(a))

# [proof->req~predicate-multiplicity~1]
def target_backward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                      +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +range: Vocabulary.Range,
                      first: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, second: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>,
                      multiplicity: Meaning.TargetMultiplicity(A,B,K,J,r,gi,range)) -> Meaning.TargetMultiplicity(A,B,H,I,q,fi,range):
  target_forward(A,B,K,H,J,I,r,q,gi,fi,range,Iso.symm(A,B,H,K,I,J,q,r,fi,gi,first),Iso.symm(A,B,H,K,I,J,q,r,fi,gi,second),multiplicity)

# [proof->req~predicate-multiplicity~1]
def source_forward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                     +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +range: Vocabulary.Range,
                     first: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, second: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>,
                     multiplicity: Meaning.SourceMultiplicity(A,B,H,I,q,fi,range)) -> Meaning.SourceMultiplicity(A,B,K,J,r,gi,range):
  target_forward(B,A,H,K,I,J,Raw.inverse(A,B,H,q),Raw.inverse(A,B,K,r),fi,gi,range,
    Iso.inverse(A,B,H,K,I,J,q,r,fi,gi,first),Iso.inverse(A,B,H,K,I,J,q,r,fi,gi,second),multiplicity)

# [proof->req~predicate-multiplicity~1]
def source_backward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                      +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +range: Vocabulary.Range,
                      first: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, second: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>,
                      multiplicity: Meaning.SourceMultiplicity(A,B,K,J,r,gi,range)) -> Meaning.SourceMultiplicity(A,B,H,I,q,fi,range):
  source_forward(A,B,K,H,J,I,r,q,gi,fi,range,Iso.symm(A,B,H,K,I,J,q,r,fi,gi,first),Iso.symm(A,B,H,K,I,J,q,r,fi,gi,second),multiplicity)
