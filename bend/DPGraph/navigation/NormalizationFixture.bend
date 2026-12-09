import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair
import ../support/Core.bend as Key
import ../isomorphism/Iso.bend as Iso
import ../inclusion/Inclusion.bend as Inclusion
import ../functionalkeys/Function.bend as Function
import ./InclusionNormalization.bend as Normalize
import ./PairKey.bend as PairKey

def identity() -> Raw.Code<Nat,Nat,Nat>:
  Function.span(Nat,Nat,Fn.identity(Nat))

def constant() -> Fn.Code<Nat,Unit>:
  Fn.Code{x => Unit{}}

def unit_span() -> Raw.Code<Nat,Unit,Nat>:
  Function.span(Nat,Unit,constant())

def inclusion() -> Inclusion.Inclusion(Nat,Nat,Nat,Nat,Nat,identity(),Fn.identity(Nat),Fn.identity(Nat),Fn.identity(Nat)):
  a => Inclusion.At{a,a,{==},{==},{==},x => y => ex => ey => Equal.trans(Nat,x,a,y,ex,Equal.sym(Nat,y,a,ey))}

def normalization_inputs() -> Normalize.Inputs<Nat,Nat,Nat,Nat,Nat,identity(),Fn.identity(Nat),Fn.identity(Nat),Fn.identity(Nat)>:
  Normalize.Inputs{(Fn.realize_identity(Nat),Fn.realize_identity(Nat)),(Fn.realize_identity(Nat),Fn.realize_identity(Nat)),
    x => {==},x => {==},inclusion(),inclusion(),x => y => eq => eq,x => y => eq => eq,
    x => y => eq => Function.respect(Nat,Nat,Fn.identity(Nat),x,y,eq),Function.single(Nat,Nat,Fn.identity(Nat))}

def Link() -> Data:
  Normalize.Link<Nat,Nat,Nat,Fn.identity(Nat),Fn.identity(Nat)>

def normalized_span() -> Raw.Code<Nat,Nat,Link()>:
  Normalize.span(Nat,Nat,Nat,Fn.identity(Nat),Fn.identity(Nat))

def normalized_key() -> Fn.Code<Link(),Pair.LinkPair<Nat,Nat>>:
  Normalize.key(Nat,Nat,Nat,Fn.identity(Nat),Fn.identity(Nat))

# [proof->req~reusable-span-laws~1]
def normalized() -> Iso.Iso<Nat,Nat,Nat,Link(),Nat,Pair.LinkPair<Nat,Nat>,identity(),normalized_span(),Fn.identity(Nat),normalized_key()>:
  Normalize.normalize(Nat,Nat,Nat,Nat,Nat,identity(),Fn.identity(Nat),Fn.identity(Nat),Fn.identity(Nat),normalization_inputs())

def source_result(-code: Iso.Code<Nat,Link()>, -n: Nat, result: Iso.ForwardAt(Nat,Nat,Nat,Link(),identity(),normalized_span(),code,n)) ->
    &link: Link() -> {Normalize.source(Nat,Nat,Nat,Fn.identity(Nat),Fn.identity(Nat),link) == n : Nat}:
  match result:
    case (link,rel):
      (link,Equal.sym(Nat,n,Normalize.source(Nat,Nat,Nat,Fn.identity(Nat),Fn.identity(Nat),link),
        Normalize.source_eq(Nat,Nat,Nat,Link(),identity(),normalized_span(),n,link,Iso.endpoints(Nat,Nat,Nat,Link(),identity(),normalized_span(),code,n,link,rel))))

# The actual normalized action retains the original infinite-carrier source.
# [proof->req~reusable-span-laws~1]
def source_action(+n: Nat) -> &link: Link() -> {Normalize.source(Nat,Nat,Nat,Fn.identity(Nat),Fn.identity(Nat),link) == n : Nat}:
  source_result(Iso.code(Nat,Nat,Nat,Link(),Nat,Pair.LinkPair<Nat,Nat>,identity(),normalized_span(),Fn.identity(Nat),normalized_key(),normalized()),n,
    Iso.forward(Nat,Nat,Nat,Link(),Nat,Pair.LinkPair<Nat,Nat>,identity(),normalized_span(),Fn.identity(Nat),normalized_key(),normalized(),n))

def pair_inputs(-B: Data, +f: Fn.Code<Nat,B>) -> PairKey.Inputs<Nat,B,Nat,Nat,Function.span(Nat,B,f),Fn.identity(Nat)>:
  PairKey.Inputs{(Function.single(Nat,B,f),x => y => eq => Function.respect(Nat,B,f,x,y,eq)),(Function.single(Nat,B,f),x => y => eq => Function.respect(Nat,B,f,x,y,eq)),
    (Function.single(Nat,B,f),x => y => eq => Function.respect(Nat,B,f,x,y,eq)),(Function.single(Nat,B,f),x => y => eq => Function.respect(Nat,B,f,x,y,eq)),Function.single(Nat,B,f),Function.single(Nat,B,f)}

def identity_value(-a: Nat, -b: Nat, red: Raw.Red(Nat,Nat,Nat,identity(),a,b)) -> {a == b : Nat}:
  match red:
    case (h,(hs,ht)):
      Equal.trans(Nat,a,h,b,Equal.sym(Nat,h,a,hs),ht)

def identity_criterion() -> PairKey.Criterion(Nat,Nat,Unit,Nat,Nat,identity(),unit_span()):
  a => a2 => b => c => first => second => third => fourth =>
    Equal.trans(Nat,a,b,a2,identity_value(a,b,first),Equal.sym(Nat,a2,b,identity_value(a2,b,third)))

# [proof->req~reusable-span-laws~1]
def pair_key() -> PairKey.PairKey(Nat,Nat,Unit,Nat,Nat,Nat,Nat,identity(),unit_span(),Fn.identity(Nat),Fn.identity(Nat)):
  PairKey.of_criterion(Nat,Nat,Unit,Nat,Nat,Nat,Nat,identity(),unit_span(),Fn.identity(Nat),Fn.identity(Nat),Function.total(Nat,Nat,Fn.identity(Nat)),Function.total(Nat,Unit,constant()),Fn.realize_identity(Nat),x => (Unit{},{==}),identity_criterion())

# [proof->req~reusable-span-laws~1]
def pair_criterion() -> PairKey.Criterion(Nat,Nat,Unit,Nat,Nat,identity(),unit_span()):
  PairKey.to_criterion(Nat,Nat,Unit,Nat,Nat,Nat,Nat,identity(),unit_span(),Fn.identity(Nat),Fn.identity(Nat),pair_inputs(Nat,Fn.identity(Nat)),pair_inputs(Unit,constant()),pair_key())

def zero_one(eq: {0n == 1n : Nat}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Nat,Bool,n => Nat.is_eq(n,0n),0n,1n,eq)))

# [proof->req~reusable-span-laws~1]
def constants_rejected(key: PairKey.PairKey(Nat,Unit,Unit,Nat,Nat,Nat,Nat,unit_span(),unit_span(),Fn.identity(Nat),Fn.identity(Nat))) -> Empty:
  zero_one(PairKey.to_criterion(Nat,Unit,Unit,Nat,Nat,Nat,Nat,unit_span(),unit_span(),Fn.identity(Nat),Fn.identity(Nat),pair_inputs(Unit,constant()),pair_inputs(Unit,constant()),key)(0n,1n,Unit{},Unit{},(0n,({==},{==})),(0n,({==},{==})),(1n,({==},{==})),(1n,({==},{==}))))

# [proof->req~reusable-span-laws~1]
def literal_relation() -> Inclusion.Inclusion(Nat,Nat,Nat,Link(),Pair.LinkPair<Nat,Nat>,normalized_span(),normalized_key(),Fn.identity(Nat),Fn.identity(Nat)):
  Normalize.of_subset(Nat,Nat,Nat,Fn.identity(Nat),Fn.identity(Nat),x => y => eq => eq,a => (a,{==}))
