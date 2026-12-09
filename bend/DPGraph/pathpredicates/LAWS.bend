import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair
import ../admitted/Composition.bend as Comp
import ../support/Core.bend as Key
import ../isomorphism/Iso.bend as Iso
import ./Inverse.bend as Inv
import ./Composition.bend as Composition
import ./Meaning.bend as Meaning
import ./Fixture.bend as Fixture

law inverse_lift:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  Iso.Iso<B,A,H,K,I,J,Raw.inverse(A,B,H,q),Raw.inverse(A,B,K,r),fi,gi>

law inverse_valid:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for validity: Key.Valid(A,B,H,I,q,key)
  Key.Valid(B,A,H,I,Raw.inverse(A,B,H,q),key)

law composition_lift:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for -H2: Data
  for -K2: Data
  for -I: Data
  for -J: Data
  for -I2: Data
  for -J2: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,C,K>
  for +q2: Raw.Code<A,B,H2>
  for +r2: Raw.Code<B,C,K2>
  for +qi: Fn.Code<H,I>
  for +ri: Fn.Code<K,J>
  for +qi2: Fn.Code<H2,I2>
  for +ri2: Fn.Code<K2,J2>
  for e: Iso.Iso<A,B,H,H2,I,I2,q,q2,qi,qi2>
  for f: Iso.Iso<B,C,K,K2,J,J2,r,r2,ri,ri2>
  Composition.Lifted(A,B,C,H,K,H2,K2,I,J,I2,J2,q,r,q2,r2,qi,ri,qi2,ri2)

law inverse_symmetry:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,A,K>
  for +qi: Fn.Code<H,I>
  for +ri: Fn.Code<K,J>
  for h: Meaning.Inverse(A,B,H,K,I,J,q,r,qi,ri)
  Meaning.Inverse(B,A,K,H,J,I,r,q,ri,qi)

law inverse_forward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -H2: Data
  for -K2: Data
  for -I: Data
  for -J: Data
  for -I2: Data
  for -J2: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,A,K>
  for +q2: Raw.Code<A,B,H2>
  for +r2: Raw.Code<B,A,K2>
  for +qi: Fn.Code<H,I>
  for +ri: Fn.Code<K,J>
  for +qi2: Fn.Code<H2,I2>
  for +ri2: Fn.Code<K2,J2>
  for e: Iso.Iso<A,B,H,H2,I,I2,q,q2,qi,qi2>
  for f: Iso.Iso<B,A,K,K2,J,J2,r,r2,ri,ri2>
  for h: Meaning.Inverse(A,B,H,K,I,J,q,r,qi,ri)
  Meaning.Inverse(A,B,H2,K2,I2,J2,q2,r2,qi2,ri2)

law inverse_backward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -H2: Data
  for -K2: Data
  for -I: Data
  for -J: Data
  for -I2: Data
  for -J2: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,A,K>
  for +q2: Raw.Code<A,B,H2>
  for +r2: Raw.Code<B,A,K2>
  for +qi: Fn.Code<H,I>
  for +ri: Fn.Code<K,J>
  for +qi2: Fn.Code<H2,I2>
  for +ri2: Fn.Code<K2,J2>
  for e: Iso.Iso<A,B,H,H2,I,I2,q,q2,qi,qi2>
  for f: Iso.Iso<B,A,K,K2,J,J2,r,r2,ri,ri2>
  for h: Meaning.Inverse(A,B,H2,K2,I2,J2,q2,r2,qi2,ri2)
  Meaning.Inverse(A,B,H,K,I,J,q,r,qi,ri)

law commutation_forward:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for -M: Data
  for -H2: Data
  for -K2: Data
  for -M2: Data
  for -I: Data
  for -J: Data
  for -N: Data
  for -I2: Data
  for -J2: Data
  for -N2: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,C,K>
  for +s: Raw.Code<A,C,M>
  for +q2: Raw.Code<A,B,H2>
  for +r2: Raw.Code<B,C,K2>
  for +s2: Raw.Code<A,C,M2>
  for +qi: Fn.Code<H,I>
  for +ri: Fn.Code<K,J>
  for +si: Fn.Code<M,N>
  for +qi2: Fn.Code<H2,I2>
  for +ri2: Fn.Code<K2,J2>
  for +si2: Fn.Code<M2,N2>
  for e: Iso.Iso<A,B,H,H2,I,I2,q,q2,qi,qi2>
  for f: Iso.Iso<B,C,K,K2,J,J2,r,r2,ri,ri2>
  for g: Iso.Iso<A,C,M,M2,N,N2,s,s2,si,si2>
  for h: Meaning.Commutation(A,B,C,H,K,M,I,J,N,q,r,s,qi,ri,si)
  Meaning.Commutation(A,B,C,H2,K2,M2,I2,J2,N2,q2,r2,s2,qi2,ri2,si2)

law commutation_backward:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for -M: Data
  for -H2: Data
  for -K2: Data
  for -M2: Data
  for -I: Data
  for -J: Data
  for -N: Data
  for -I2: Data
  for -J2: Data
  for -N2: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,C,K>
  for +s: Raw.Code<A,C,M>
  for +q2: Raw.Code<A,B,H2>
  for +r2: Raw.Code<B,C,K2>
  for +s2: Raw.Code<A,C,M2>
  for +qi: Fn.Code<H,I>
  for +ri: Fn.Code<K,J>
  for +si: Fn.Code<M,N>
  for +qi2: Fn.Code<H2,I2>
  for +ri2: Fn.Code<K2,J2>
  for +si2: Fn.Code<M2,N2>
  for e: Iso.Iso<A,B,H,H2,I,I2,q,q2,qi,qi2>
  for f: Iso.Iso<B,C,K,K2,J,J2,r,r2,ri,ri2>
  for g: Iso.Iso<A,C,M,M2,N,N2,s,s2,si,si2>
  for h: Meaning.Commutation(A,B,C,H2,K2,M2,I2,J2,N2,q2,r2,s2,qi2,ri2,si2)
  Meaning.Commutation(A,B,C,H,K,M,I,J,N,q,r,s,qi,ri,si)

law triangle:
  for -H: Data
  Meaning.Commutation(Unit,Unit,Unit,H,Unit,H,H,Unit,H,Fixture.parallel(H),Fixture.parallel(Unit),Fixture.parallel(H),Fn.identity(H),Fn.identity(Unit),Fn.identity(H))

law empty_triangle:
  Meaning.Commutation(Unit,Unit,Unit,Empty,Unit,Empty,Empty,Unit,Empty,Fixture.parallel(Empty),Fixture.parallel(Unit),Fixture.parallel(Empty),Fn.identity(Empty),Fn.identity(Unit),Fn.identity(Empty))

law infinite_triangle:
  Meaning.Commutation(Unit,Unit,Unit,Nat,Unit,Nat,Nat,Unit,Nat,Fixture.parallel(Nat),Fixture.parallel(Unit),Fixture.parallel(Nat),Fn.identity(Nat),Fn.identity(Unit),Fn.identity(Nat))

law relabeled:
  Meaning.Commutation(Unit,Unit,Unit,Bool,Unit,Bool,Bool,Unit,Bool,Fixture.parallel(Bool),Fixture.parallel(Unit),Fixture.parallel(Bool),Fn.identity(Bool),Fn.identity(Unit),Fn.identity(Bool))

law one_direct_rejected:
  for e: Iso.Iso<Unit,Unit,Fixture.Path(Bool),Unit,Pair.LinkPair<Bool,Unit>,Unit,Fixture.composite(Bool),Fixture.parallel(Unit),Fixture.path_key(Bool),Fn.identity(Unit)>
  Empty

law reductions_forward:
  for +a: Unit
  for +b: Unit
  for red: Raw.Red(Unit,Unit,Fixture.Path(Bool),Fixture.composite(Bool),a,b)
  Raw.Red(Unit,Unit,Unit,Fixture.parallel(Unit),a,b)

law reductions_backward:
  for +a: Unit
  for +b: Unit
  for red: Raw.Red(Unit,Unit,Unit,Fixture.parallel(Unit),a,b)
  Raw.Red(Unit,Unit,Fixture.Path(Bool),Fixture.composite(Bool),a,b)

law inverse_witness:
  Meaning.Inverse(Bool,Unit,Bool,Bool,Bool,Bool,Fixture.outgoing(),Raw.inverse(Bool,Unit,Bool,Fixture.outgoing()),Fn.identity(Bool),Fn.identity(Bool))

law inverse_not_categorical:
  for e: Iso.Iso<Bool,Bool,Fixture.BackPath(),Bool,Pair.LinkPair<Bool,Bool>,Bool,Fixture.back_composite(),Comp.identity(Bool),Fixture.back_key(),Fn.identity(Bool)>
  Empty

law candidate_path_reflects:
  for +p: Fixture.Path(Bool)
  for +q: Fixture.Path(Bool)
  for same: Key.Same(Fixture.Path(Bool),Pair.LinkPair<Bool,Unit>,Fixture.path_key(Bool),Fixture.candidate_path(p),Fixture.candidate_path(q))
  Key.Same(Fixture.Path(Bool),Pair.LinkPair<Bool,Unit>,Fixture.path_key(Bool),p,q)

law candidate_lift_action:
  for +p: Fixture.Path(Bool)
  Key.Same(Fixture.Path(Bool),Pair.LinkPair<Bool,Unit>,Fixture.path_key(Bool),Fixture.candidate_path(p),Fixture.lifted_image(p))

law candidate_endpoints:
  for +p: Fixture.Path(Bool)
  Ends.Ends<Unit,Unit,Fixture.Path(Bool),Fixture.Path(Bool),Fixture.composite(Bool),Fixture.composite(Bool),p,Fixture.candidate_path(p)>

law triangle_image:
  for -H: Data
  for +h: H
  {Fixture.triangle_image(H,h) == h : H}

law observations:
  {Fixture.main() == [1n,0n,1n,0n,1n,5n] : List<&2,Nat>}
