import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Composition.bend as Comp
import ../support/Core.bend as Key
import ../predicates/Unary.bend as Unary
import ../isomorphism/Iso.bend as Iso
import ./Ambient.bend as Ambient
import ./Inclusion.bend as Inclusion
import ./Fixture.bend as Fixture

law ambient_identity:
  for -A: Data
  Ambient.Embedding<A,A>

law from_standard:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for target: Fn.Realizes(H,B,Raw.target(A,B,H,q))
  for standard: Inclusion.Standard(U,A,B,H,I,q,key,fa,fb)
  Inclusion.Inclusion(U,A,B,H,I,q,key,fa,fb)

law to_total:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for inclusion: Inclusion.Inclusion(U,A,B,H,I,q,key,fa,fb)
  Unary.Total(A,B,H,q)

law to_single:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for source: Fn.Realizes(H,A,Raw.source(A,B,H,q))
  for inclusion: Inclusion.Inclusion(U,A,B,H,I,q,key,fa,fb)
  Unary.SingleValued(A,B,H,I,q,key)

law to_set:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for source: Fn.Realizes(H,A,Raw.source(A,B,H,q))
  for inclusion: Inclusion.Inclusion(U,A,B,H,I,q,key,fa,fb)
  Unary.SetValued(A,B,H,I,q,key)

law to_literal:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for source: Fn.Realizes(H,A,Raw.source(A,B,H,q))
  for respect: Key.Respect(A,B,H,I,q,key)
  for inclusion: Inclusion.Inclusion(U,A,B,H,I,q,key,fa,fb)
  Inclusion.Literal(U,A,B,H,q,fa,fb)

law subset:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for inclusion: Inclusion.Inclusion(U,A,B,H,I,q,key,fa,fb)
  Inclusion.Subset(U,A,B,fa,fb)

law identity:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for inclusion: Inclusion.Inclusion(U,A,B,H,I,q,key,fa,fb)
  for +a: A
  Inclusion.IdentityAt<U,A,B,H,I,q,key,fa,fb,a>

law iso_forward:
  for -U: Data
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
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for inclusion: Inclusion.Inclusion(U,A,B,H,I,q,fi,fa,fb)
  Inclusion.Inclusion(U,A,B,K,J,r,gi,fa,fb)

law iso_backward:
  for -U: Data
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
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for inclusion: Inclusion.Inclusion(U,A,B,K,J,r,gi,fa,fb)
  Inclusion.Inclusion(U,A,B,H,I,q,fi,fa,fb)

law identity_inclusion:
  for -A: Data
  Inclusion.Inclusion(A,A,A,A,A,Comp.identity(A),Fn.identity(A),Fn.identity(A),Fn.identity(A))

law literal:
  Inclusion.Inclusion(Bool,Bool,Bool,Bool,Bool,Fixture.selected(False{}),Fn.identity(Bool),Fn.identity(Bool),Fn.identity(Bool))

law selected_valid:
  for +move: Bool
  Key.Valid(Bool,Bool,Bool,Bool,Fixture.selected(move),Fn.identity(Bool))

law moving_rejected:
  for inclusion: Inclusion.Inclusion(Bool,Bool,Bool,Bool,Bool,Fixture.selected(True{}),Fn.identity(Bool),Fn.identity(Bool),Fn.identity(Bool))
  Empty

law duplicate:
  Inclusion.Inclusion(Unit,Unit,Unit,Bool,Unit,Fixture.duplicate_span(),Fixture.duplicate_key(),Fn.identity(Unit),Fn.identity(Unit))

law duplicate_valid:
  Key.Valid(Unit,Unit,Bool,Unit,Fixture.duplicate_span(),Fixture.duplicate_key())

law distinct_rejected:
  for inclusion: Inclusion.Inclusion(Unit,Unit,Unit,Bool,Bool,Fixture.duplicate_span(),Fn.identity(Bool),Fn.identity(Unit),Fn.identity(Unit))
  Empty

law empty:
  Inclusion.Inclusion(Bool,Empty,Bool,Empty,Empty,Fixture.empty_span(),Fn.identity(Empty),Fn.Code{Fixture.void_bool},Fn.identity(Bool))

law proper_source_valid:
  Ambient.Valid(Unit,Bool,Fixture.proper_source())

law proper_valid:
  Key.Valid(Unit,Bool,Unit,Unit,Fixture.proper_span(),Fn.identity(Unit))

law proper:
  Inclusion.Inclusion(Bool,Unit,Bool,Unit,Unit,Fixture.proper_span(),Fn.identity(Unit),Fixture.proper_source(),Fn.identity(Bool))

law checker_sound:
  for +move: Bool
  for accepted: {Fixture.candidate(move) == True{} : Bool}
  Inclusion.Inclusion(Bool,Bool,Bool,Bool,Bool,Fixture.selected(move),Fn.identity(Bool),Fn.identity(Bool),Fn.identity(Bool))

law checker_complete:
  for +move: Bool
  for inclusion: Inclusion.Inclusion(Bool,Bool,Bool,Bool,Bool,Fixture.selected(move),Fn.identity(Bool),Fn.identity(Bool),Fn.identity(Bool))
  {Fixture.candidate(move) == True{} : Bool}

law infinite_target:
  for +n: Nat
  {Fixture.infinite_target(n) == n : Nat}

law observations:
  {Fixture.main() == [1n,0n,0n,1n,5n,1n,0n] : List<&2,Nat>}
