import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../family/Family.bend as Family
import ../bagkeys/Fiber.bend as Fiber
import ../signature/Vocabulary.bend as Vocabulary
import ./Range.bend as Range

# Count original outgoing link identities separately for every source object.
# [impl->req~predicate-multiplicity~1]
def TargetMultiplicity(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +range: Vocabulary.Range) -> Type:
  @+a: A -> Range.InRange(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),range)

# Incoming multiplicity is outgoing multiplicity after swapping the legs.
# [impl->req~predicate-multiplicity~1]
def SourceMultiplicity(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +range: Vocabulary.Range) -> Type:
  TargetMultiplicity(B,A,H,I,Raw.inverse(A,B,H,q),key,range)

# [proof->req~predicate-multiplicity~1]
def source_to_target_inverse(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +range: Vocabulary.Range,
                               multiplicity: SourceMultiplicity(A,B,H,I,q,key,range)) -> TargetMultiplicity(B,A,H,I,Raw.inverse(A,B,H,q),key,range):
  multiplicity

# [proof->req~predicate-multiplicity~1]
def source_of_target_inverse(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +range: Vocabulary.Range,
                               multiplicity: TargetMultiplicity(B,A,H,I,Raw.inverse(A,B,H,q),key,range)) -> SourceMultiplicity(A,B,H,I,q,key,range):
  multiplicity

# [proof->req~predicate-multiplicity~1]
def target_to_source_inverse(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +range: Vocabulary.Range,
                               multiplicity: TargetMultiplicity(A,B,H,I,q,key,range)) -> SourceMultiplicity(B,A,H,I,Raw.inverse(A,B,H,q),key,range):
  match q:
    case Raw.Code{source,target}:
      multiplicity

# [proof->req~predicate-multiplicity~1]
def target_of_source_inverse(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +range: Vocabulary.Range,
                               multiplicity: SourceMultiplicity(B,A,H,I,Raw.inverse(A,B,H,q),key,range)) -> TargetMultiplicity(A,B,H,I,q,key,range):
  match q:
    case Raw.Code{source,target}:
      multiplicity
