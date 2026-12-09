import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ./BatchedIso.bend as Iso
import ../signature/Index.bend as Index
import ../signature/Vocabulary.bend as Vocabulary
import ./Embedding.bend as Embedding

# The lower bound embeds distinct finite positions into represented identities.
# [impl->req~predicate-multiplicity~1]
def Lower(-H: Data, -I: Data, +key: Fn.Code<H,I>, lower: Nat) -> Type:
  Embedding.Embedding<Index.At(lower),H,Index.At(lower),I,Fn.identity(Index.At(lower)),key>

# An unbounded upper limit introduces no embedding or finiteness condition.
# [impl->req~predicate-multiplicity~1]
def Upper(-H: Data, -I: Data, +key: Fn.Code<H,I>, upper: Vocabulary.Upper) -> Type:
  match upper:
    case Vocabulary.Finite{n}:
      Embedding.Embedding<H,Index.At(n),I,Index.At(n),key,Fn.identity(Index.At(n))>
    case Vocabulary.Unbounded{}:
      Unit

# Invalid finite intervals remain expressible and cannot gain false witnesses.
# [impl->req~predicate-multiplicity~1]
def InRange(-H: Data, -I: Data, +key: Fn.Code<H,I>, range: Vocabulary.Range) -> Type:
  match range:
    case Vocabulary.Range{lower,upper}:
      Lower(H,I,key,lower) & Upper(H,I,key,upper)

def upper_transport(-H: Data, -K: Data, -I: Data, -J: Data, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +upper: Vocabulary.Upper,
                      back: Embedding.Embedding<K,H,J,I,gi,fi>, bound: Upper(H,I,fi,upper)) -> Upper(K,J,gi,upper):
  match upper:
    case Vocabulary.Finite{n}:
      Embedding.trans(K,H,Index.At(n),J,I,Index.At(n),gi,fi,Fn.identity(Index.At(n)),back,bound)
    case Vocabulary.Unbounded{}:
      Unit{}

# Cardinal bounds transport along embeddings in both directions.
# [proof->req~predicate-multiplicity~1]
def transport(-H: Data, -K: Data, -I: Data, -J: Data, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +range: Vocabulary.Range,
                forth: Embedding.Embedding<H,K,I,J,fi,gi>, back: Embedding.Embedding<K,H,J,I,gi,fi>, bounds: InRange(H,I,fi,range)) -> InRange(K,J,gi,range):
  match range:
    case Vocabulary.Range{lower,upper}:
      match bounds:
        case (lo,hi):
          (Embedding.trans(Index.At(lower),H,K,Index.At(lower),I,J,Fn.identity(Index.At(lower)),fi,gi,lo,forth),upper_transport(H,K,I,J,fi,gi,upper,back,hi))

# [proof->req~predicate-multiplicity~1]
def iso_forward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                  +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +range: Vocabulary.Range,
                  first: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, second: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, bounds: InRange(H,I,fi,range)) -> InRange(K,J,gi,range):
  transport(H,K,I,J,fi,gi,range,Embedding.of_iso(A,B,H,K,I,J,q,r,fi,gi,first),
    Embedding.of_iso(A,B,K,H,J,I,r,q,gi,fi,Iso.symm(A,B,H,K,I,J,q,r,fi,gi,second)),bounds)

# [proof->req~predicate-multiplicity~1]
def iso_backward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                   +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +range: Vocabulary.Range,
                   first: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, second: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, bounds: InRange(K,J,gi,range)) -> InRange(H,I,fi,range):
  iso_forward(A,B,K,H,J,I,r,q,gi,fi,range,Iso.symm(A,B,H,K,I,J,q,r,fi,gi,first),Iso.symm(A,B,H,K,I,J,q,r,fi,gi,second),bounds)

# [proof->req~predicate-multiplicity~1]
def zero_unbounded(-H: Data, -I: Data, +key: Fn.Code<H,I>) -> InRange(H,I,key,Vocabulary.Range{0n,Vocabulary.Unbounded{}}):
  (Embedding.empty(H,I,key),Unit{})

# [proof->req~predicate-multiplicity~1]
def exact_finite(+n: Nat) -> InRange(Index.At(n),Index.At(n),Fn.identity(Index.At(n)),Vocabulary.Range{n,Vocabulary.Finite{n}}):
  (Embedding.refl(Index.At(n),Index.At(n),Fn.identity(Index.At(n))),Embedding.refl(Index.At(n),Index.At(n),Fn.identity(Index.At(n))))
