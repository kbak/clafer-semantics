import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../admitted/Pair.bend as Pair
import ../admitted/Span.bend as Ends
import ../admitted/Composition.bend as Comp
import ../support/Core.bend as Key
import ../support/Fixture.bend as Support
import ../inclusion/Inclusion.bend as Inclusion
import ../inclusion/Fixture.bend as Included
import ../predicates/TwoSupport.bend as Two
import ../signature/Index.bend as Index
import ../isomorphism/Iso.bend as Iso
import ./Family.bend as Family
import ./Meaning.bend as Meaning
import ./Transport.bend as Transport
import ./Fixture.bend as Fixture

law zero_to_empty:
  for -B: Data
  for -A: Index.At(0n) -> Data
  for -H: Index.At(0n) -> Data
  for -I: Index.At(0n) -> Data
  for +family: Family.Code<Index.At(0n),B,A,H,I>
  for cover: Meaning.Cover(Index.At(0n),B,A,H,I,family)
  (@+b: B -> Empty)

law zero_of_empty:
  for -B: Data
  for -A: Index.At(0n) -> Data
  for -H: Index.At(0n) -> Data
  for -I: Index.At(0n) -> Data
  for +family: Family.Code<Index.At(0n),B,A,H,I>
  for empty: @+b: B -> Empty
  Meaning.Cover(Index.At(0n),B,A,H,I,family)

law zero_disjoint:
  for -B: Data
  for -A: Index.At(0n) -> Data
  for -H: Index.At(0n) -> Data
  for -I: Index.At(0n) -> Data
  for +family: Family.Code<Index.At(0n),B,A,H,I>
  Meaning.Disjoint(Index.At(0n),B,A,H,I,family)

law image:
  for -N: Data
  for -B: Data
  for -A: N -> Data
  for -H: N -> Data
  for -K: N -> Data
  for -I: N -> Data
  for -J: N -> Data
  for +f: Family.Code<N,B,A,H,I>
  for +g: Family.Code<N,B,A,K,J>
  for -i: N
  for +h: H(i)
  for e: Transport.MemberIso(N,B,A,H,K,I,J,f,g,i)
  Transport.TargetImage(N,B,A,H,K,I,J,f,g,i,h)

law preimage:
  for -N: Data
  for -B: Data
  for -A: N -> Data
  for -H: N -> Data
  for -K: N -> Data
  for -I: N -> Data
  for -J: N -> Data
  for +f: Family.Code<N,B,A,H,I>
  for +g: Family.Code<N,B,A,K,J>
  for -i: N
  for +k: K(i)
  for e: Transport.MemberIso(N,B,A,H,K,I,J,f,g,i)
  Transport.TargetPreimage(N,B,A,H,K,I,J,f,g,i,k)

law cover_forward:
  for -N: Data
  for -B: Data
  for -A: N -> Data
  for -H: N -> Data
  for -K: N -> Data
  for -I: N -> Data
  for -J: N -> Data
  for +f: Family.Code<N,B,A,H,I>
  for +g: Family.Code<N,B,A,K,J>
  for isos: Transport.Isos(N,B,A,H,K,I,J,f,g)
  for cover: Meaning.Cover(N,B,A,H,I,f)
  Meaning.Cover(N,B,A,K,J,g)

law cover_backward:
  for -N: Data
  for -B: Data
  for -A: N -> Data
  for -H: N -> Data
  for -K: N -> Data
  for -I: N -> Data
  for -J: N -> Data
  for +f: Family.Code<N,B,A,H,I>
  for +g: Family.Code<N,B,A,K,J>
  for isos: Transport.Isos(N,B,A,H,K,I,J,f,g)
  for cover: Meaning.Cover(N,B,A,K,J,g)
  Meaning.Cover(N,B,A,H,I,f)

law disjoint_forward:
  for -N: Data
  for -B: Data
  for -A: N -> Data
  for -H: N -> Data
  for -K: N -> Data
  for -I: N -> Data
  for -J: N -> Data
  for +f: Family.Code<N,B,A,H,I>
  for +g: Family.Code<N,B,A,K,J>
  for isos: Transport.Isos(N,B,A,H,K,I,J,f,g)
  for disjoint: Meaning.Disjoint(N,B,A,H,I,f)
  Meaning.Disjoint(N,B,A,K,J,g)

law disjoint_backward:
  for -N: Data
  for -B: Data
  for -A: N -> Data
  for -H: N -> Data
  for -K: N -> Data
  for -I: N -> Data
  for -J: N -> Data
  for +f: Family.Code<N,B,A,H,I>
  for +g: Family.Code<N,B,A,K,J>
  for isos: Transport.Isos(N,B,A,H,K,I,J,f,g)
  for disjoint: Meaning.Disjoint(N,B,A,K,J,g)
  Meaning.Disjoint(N,B,A,H,I,f)

law refl:
  for -N: Data
  for -B: Data
  for -A: N -> Data
  for -H: N -> Data
  for -I: N -> Data
  for +f: Family.Code<N,B,A,H,I>
  Transport.Isos(N,B,A,H,H,I,I,f,f)

law flip:
  for -N: Data
  for -B: Data
  for -A: N -> Data
  for -H: N -> Data
  for -K: N -> Data
  for -I: N -> Data
  for -J: N -> Data
  for +f: Family.Code<N,B,A,H,I>
  for +g: Family.Code<N,B,A,K,J>
  for isos: Transport.Isos(N,B,A,H,K,I,J,f,g)
  Transport.Isos(N,B,A,K,H,J,I,g,f)

law member:
  for -N: Data
  for -B: Data
  for -A: N -> Data
  for -H: N -> Data
  for -K: N -> Data
  for -I: N -> Data
  for -J: N -> Data
  for +f: Family.Code<N,B,A,H,I>
  for +g: Family.Code<N,B,A,K,J>
  for isos: Transport.Isos(N,B,A,H,K,I,J,f,g)
  for +i: N
  Transport.MemberIso(N,B,A,H,K,I,J,f,g,i)

law partition_valid:
  Family.Valid(Bool,Bool,Fixture.Units,Fixture.Bools,Fixture.Bools,Fixture.partition())

law partition_cover:
  Meaning.Cover(Bool,Bool,Fixture.Units,Fixture.Bools,Fixture.Bools,Fixture.partition())

law partition_disjoint:
  Meaning.Disjoint(Bool,Bool,Fixture.Units,Fixture.Bools,Fixture.Bools,Fixture.partition())

law partition_bag:
  for +i: Bool
  for injective: Key.Injective(Unit,Bool,Bool,Bool, Family.member(Bool,Bool,Fixture.Units,Fixture.Bools,Fixture.Bools,Fixture.partition(),i),Family.key(Bool,Bool,Fixture.Units,Fixture.Bools,Fixture.Bools,Fixture.partition(),i))
  Empty

law bag_valid:
  Family.Valid(Bool,Fixture.Target(),Fixture.Units,Fixture.Bags,Fixture.Bags,Fixture.bag_partition())

law bag_cover_at:
  for +b: Fixture.Target()
  Meaning.At(Bool,Fixture.Target(),Fixture.Units,Fixture.Bags,Fixture.Bags,Fixture.bag_partition(),b)

law bag_cover:
  Meaning.Cover(Bool,Fixture.Target(),Fixture.Units,Fixture.Bags,Fixture.Bags,Fixture.bag_partition())

law bag_disjoint:
  Meaning.Disjoint(Bool,Fixture.Target(),Fixture.Units,Fixture.Bags,Fixture.Bags,Fixture.bag_partition())

law transported_bag_cover:
  Meaning.Cover(Bool,Fixture.Target(),Fixture.Units,Fixture.Bags,Fixture.Bags,Fixture.bag_partition())

law transported_bag_disjoint:
  Meaning.Disjoint(Bool,Fixture.Target(),Fixture.Units,Fixture.Bags,Fixture.Bags,Fixture.bag_partition())

law bag_not_set:
  for +i: Bool
  for +n: Nat
  for injective: Key.Injective(Unit,Fixture.Target(),Fixture.Bag(),Fixture.Bag(), Family.member(Bool,Fixture.Target(),Fixture.Units,Fixture.Bags,Fixture.Bags,Fixture.bag_partition(),i),Family.key(Bool,Fixture.Target(),Fixture.Units,Fixture.Bags,Fixture.Bags,Fixture.bag_partition(),i))
  Empty

law repeated_valid:
  Family.Valid(Bool,Unit,Fixture.Units,Fixture.Units,Fixture.Units,Fixture.repeated())

law repeated_inclusion:
  for +i: Bool
  Inclusion.Inclusion(Unit,Unit,Unit,Unit,Unit,
    Family.member(Bool,Unit,Fixture.Units,Fixture.Units,Fixture.Units,Fixture.repeated(),i),Family.key(Bool,Unit,Fixture.Units,Fixture.Units,Fixture.Units,Fixture.repeated(),i),Fn.identity(Unit),Fn.identity(Unit))

law repeated_cover:
  Meaning.Cover(Bool,Unit,Fixture.Units,Fixture.Units,Fixture.Units,Fixture.repeated())

law repeated_rejected:
  for disjoint: Meaning.Disjoint(Bool,Unit,Fixture.Units,Fixture.Units,Fixture.Units,Fixture.repeated())
  Empty

law empty_disjoint:
  Meaning.Disjoint(Bool,Unit,Fixture.Units,Fixture.Empties,Fixture.Empties,Fixture.empty_family())

law empty_not_cover:
  for cover: Meaning.Cover(Bool,Unit,Fixture.Units,Fixture.Empties,Fixture.Empties,Fixture.empty_family())
  Empty

law fixture_zero_disjoint:
  Meaning.Disjoint(Empty,Unit,Fixture.ZeroUnits,Fixture.ZeroLinks,Fixture.ZeroLinks,Fixture.zero_family())

law zero_not_cover:
  for cover: Meaning.Cover(Empty,Unit,Fixture.ZeroUnits,Fixture.ZeroLinks,Fixture.ZeroLinks,Fixture.zero_family())
  Empty

law zero_empty_cover:
  Meaning.Cover(Empty,Empty,Fixture.ZeroUnits,Fixture.ZeroLinks,Fixture.ZeroLinks,Fixture.zero_empty_family())

law singleton_valid:
  for +s0: Bool
  for +s1: Bool
  for +t0: Bool
  for +t1: Bool
  Family.Valid(Bool,Bool,Fixture.Bools,Fixture.Units,Fixture.Units,Fixture.singleton_family(s0,s1,t0,t1))

law checker_sound:
  for +s0: Bool
  for +s1: Bool
  for +t0: Bool
  for +t1: Bool
  for accepted: {Fixture.candidate(s0,s1,t0,t1) == True{} : Bool}
  Meaning.Disjoint(Bool,Bool,Fixture.Bools,Fixture.Units,Fixture.Units,Fixture.singleton_family(s0,s1,t0,t1))

law checker_complete:
  for +s0: Bool
  for +s1: Bool
  for +t0: Bool
  for +t1: Bool
  for disjoint: Meaning.Disjoint(Bool,Bool,Fixture.Bools,Fixture.Units,Fixture.Units,Fixture.singleton_family(s0,s1,t0,t1))
  {Fixture.candidate(s0,s1,t0,t1) == True{} : Bool}

law partition_index:
  for +b: Bool
  {Fixture.partition_index(b) == b : Bool}

law infinite_member:
  for +n: Nat
  {Fixture.infinite_member(n) == True{} : Bool}

law infinite_link:
  for +n: Nat
  {Fixture.infinite_link(n) == n : Nat}

law observations:
  {Fixture.main() == [0n,0n,1n,1n,0n,1n,1n,5n] : List<&2,Nat>}
