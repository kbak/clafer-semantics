import Base
import ../signature/Index.bend as Index
import ../semantic/Function.bend as Fn
import ../isomorphism/Iso.bend as Iso
import ./Finite.bend as Finite
import ./Batch.bend as Batch
import ./Embedding.bend as Embedding

# A single coherent finite sample suffices to refute a purported finite upper bound.
def reflect(+n: Nat, -code: Iso.Code<Nat,Index.At(n)>, +values: Finite.Vec(Index.At(n),1n+n),
              +relations: Batch.Related(Unit,Unit,Nat,Index.At(n),Embedding.point(Nat),Embedding.point(Index.At(n)),code,1n+n,Finite.naturals(1n+n),values),
              into: Iso.Into(Unit,Unit,Nat,Index.At(n),Nat,Index.At(n),Embedding.point(Nat),Embedding.point(Index.At(n)),Fn.identity(Nat),Fn.identity(Index.At(n)),code),
              +i: Index.At(1n+n), +j: Index.At(1n+n), same: {Finite.get(Index.At(n),1n+n,values,i) == Finite.get(Index.At(n),1n+n,values,j) : Index.At(n)}) -> {i == j : Index.At(1n+n)}:
  Finite.naturals_injective(1n+n,i,j,
    into(Finite.get(Nat,1n+n,Finite.naturals(1n+n),i),Finite.get(Nat,1n+n,Finite.naturals(1n+n),j),
      Finite.get(Index.At(n),1n+n,values,i),Finite.get(Index.At(n),1n+n,values,j),same,
      Batch.get(Unit,Unit,Nat,Index.At(n),Embedding.point(Nat),Embedding.point(Index.At(n)),code,1n+n,Finite.naturals(1n+n),values,relations,i),
      Batch.get(Unit,Unit,Nat,Index.At(n),Embedding.point(Nat),Embedding.point(Index.At(n)),code,1n+n,Finite.naturals(1n+n),values,relations,j)))

def reject_batch(+n: Nat, -code: Iso.Code<Nat,Index.At(n)>,
                   into: Iso.Into(Unit,Unit,Nat,Index.At(n),Nat,Index.At(n),Embedding.point(Nat),Embedding.point(Index.At(n)),Fn.identity(Nat),Fn.identity(Index.At(n)),code),
                   result: Batch.ForwardAt(Unit,Unit,Nat,Index.At(n),Embedding.point(Nat),Embedding.point(Index.At(n)),code,1n+n,Finite.naturals(1n+n))) -> Empty:
  match result:
    case (+values,relations):
      Finite.no_injection(n,values,i => j => same => reflect(n,code,values,relations,into,i,j,same))

# No finite upper cardinal bound can admit the infinite identity-key carrier.
# The domain is Nat, not a bounded test prefix; the contradiction samples n+1 witnesses.
# [proof->req~predicate-multiplicity~1]
def nat_no_finite(+n: Nat, e: Embedding.Embedding<Nat,Index.At(n),Nat,Index.At(n),Fn.identity(Nat),Fn.identity(Index.At(n))>) -> Empty:
  match e:
    case Embedding.Embedding{code,forth,out,into}:
      reject_batch(n,code,into,forth(1n+n,Finite.naturals(1n+n)))
