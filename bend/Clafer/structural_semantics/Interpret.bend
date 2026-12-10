import Base
import ./Core.bend as Core
import ./Structural.bend as Structural
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../shape/Roles.bend as ShapeRoles
import ../shape/Slots.bend as Slots
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/Shared.bend as Shared
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../compile_local/Id.bend as LocalId
import ../compile_local/Bank.bend as LocalBank
import ../../FormalCD/canonical_builtins/Packet.bend as UnaryPacket
import ../../FormalCD/canonical_restrictions/Choice.bend as Choice
import ../../FormalCD/canonical_restrictions/Pair.bend as PairPacket
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Binding
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/bagkeys/Fiber.bend as BagFiber
import ../../DPGraph/family/Family.bend as SpanFamily
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/inclusion/Inclusion.bend as LawInclusion
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/BatchedIso.bend as BatchedIso
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Meaning.bend as Multiplicity
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/multiplicity/Transport.bend as MultTransport
import ../../DPGraph/navigation/CompositeFiber.bend as CompFiber
import ../../DPGraph/navigation/InclusionNormalization.bend as InclNorm
import ../../DPGraph/navigation/One.bend as One
import ../../DPGraph/navigation/OneSpan.bend as OneSpan
import ../../DPGraph/navigation/PairKey.bend as PairKey
import ../../DPGraph/navigation/Unique.bend as Unique
import ../../DPGraph/pathpredicates/Composition.bend as Composition
import ../../DPGraph/pathpredicates/Meaning.bend as Path
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key

# SoSyM B.1–B.5, §6.2.3–6.2.5 and Table 3/A.1: shared-object/span realization
# of structural roles on the canonical MCS role graph, plus relational and
# occurrence-count representation lemmas (Interpretation.lean, Relational.lean).

# CPS unwrappers so pattern matching never sees concrete Raw.Code / Fn.Code indices.
def with_pullback(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
    -C_motive: Key.Pullback<A,B,C,H,K,q,r> -> Type,
    +p: Key.Pullback<A,B,C,H,K,q,r>,
    k: @+h: H -> @+k2: K -> @+m: Key.Matching(A,B,C,H,K,q,r,h,k2) -> C_motive(Key.Pullback{h,k2,m})) ->
    C_motive(p):
  match p:
    case Key.Pullback{h,k2,m}: k(h,k2,m)

def with_pullback_data(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
    -C_motive: Key.Pullback<A,B,C,H,K,q,r> -> Data,
    +p: Key.Pullback<A,B,C,H,K,q,r>,
    k: @+h: H -> @+k2: K -> @+m: Key.Matching(A,B,C,H,K,q,r,h,k2) -> C_motive(Key.Pullback{h,k2,m})) ->
    C_motive(p):
  match p:
    case Key.Pullback{h,k2,m}: k(h,k2,m)

def with_unique_at(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A, -R: Type,
    at: Unique.At<A,B,H,q,a>,
    k: @+tgt: B -> Raw.Red(A,B,H,q,a,tgt) ->
       (@+b1: B -> @+b2: B -> Raw.Red(A,B,H,q,a,b1) -> Raw.Red(A,B,H,q,a,b2) -> {b1 == b2 : B}) -> R) -> R:
  match at:
    case Unique.At{tgt,wit,uniq}: k(tgt,wit,uniq)

def fiber_member(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -a: A,
    f: SpanFamily.Fiber<A,B,H,q,a>) ->
    SpanFamily.Member(A,B,H,q,a,SpanFamily.index(A,B,H,q,a,f)):
  match f:
    case SpanFamily.Fiber{h,owned}: owned

def parent_or_self(+n: Nat, +m: Core.Core<n>, +d: Index.At(n)) -> Index.At(n):
  FamilyRef.get(Index.At(n),Core.row_parent(n,m,d),d)

def target_or_self(+n: Nat, +m: Core.Core<n>, +d: Index.At(n)) -> Index.At(n):
  FamilyRef.get(Index.At(n),Core.row_target(n,m,d),d)

def parent_or_self_eq(+n: Nat, +m: Core.Core<n>, +d: Index.At(n), +p: Index.At(n),
    hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>}) ->
    {parent_or_self(n,m,d) == p : Index.At(n)}:
  Equal.cong(Maybe<&2,Index.At(n)>,Index.At(n),o => FamilyRef.get(Index.At(n),o,d),
    Core.row_parent(n,m,d),Some{p},hp)

def target_or_self_eq(+n: Nat, +m: Core.Core<n>, +d: Index.At(n), +t: Index.At(n),
    ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>}) ->
    {target_or_self(n,m,d) == t : Index.At(n)}:
  Equal.cong(Maybe<&2,Index.At(n)>,Index.At(n),o => FamilyRef.get(Index.At(n),o,d),
    Core.row_target(n,m,d),Some{t},ht)

# Ambient ownership equation with erased vertex code so Data records can index by -v.
def CarrierOwned(-U: Data, v: Vertex.Code<U>, -x: Vertex.Carrier(U,v), -u: U) -> Data:
  match v:
    case Vertex.Code{A,Fn.Code{e}}:
      {e(Vertex.unbox(A,x)) == u : U}

def owned_from_ambient(-U: Data, +v: Vertex.Code<U>, -x: Vertex.Carrier(U,v), -u: U,
    eq: Ambient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),x,u)) ->
    CarrierOwned(U,v,x,u):
  match v:
    case Vertex.Code{A,Fn.Code{e}}: eq

def owned_to_ambient(-U: Data, +v: Vertex.Code<U>, -x: Vertex.Carrier(U,v), -u: U,
    eq: CarrierOwned(U,v,x,u)) ->
    Ambient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),x,u):
  match v:
    case Vertex.Code{A,Fn.Code{e}}: eq

def owned_cast_x(-U: Data, -v: Vertex.Code<U>, -x1: Vertex.Carrier(U,v), -x2: Vertex.Carrier(U,v),
    -u: U, ex: {x1 == x2 : Vertex.Carrier(U,v)}, o1: CarrierOwned(U,v,x1,u)) -> CarrierOwned(U,v,x2,u):
  %ex : CarrierOwned(U,v,_,u)
  o1

def owned_cast_u(-U: Data, -v: Vertex.Code<U>, -x: Vertex.Carrier(U,v),
    -u1: U, -u2: U, eu: {u1 == u2 : U}, o1: CarrierOwned(U,v,x,u1)) -> CarrierOwned(U,v,x,u2):
  %eu : CarrierOwned(U,v,x,_)
  o1

def owned_same_u(-U: Data, +v: Vertex.Code<U>, -x1: Vertex.Carrier(U,v), -x2: Vertex.Carrier(U,v),
    -u1: U, -u2: U,
    ex: {x1 == x2 : Vertex.Carrier(U,v)},
    o1: CarrierOwned(U,v,x1,u1),
    o2: CarrierOwned(U,v,x2,u2)) -> {u1 == u2 : U}:
  Structural.member_same_ambient(U,v,u1,u2,x2,
    owned_to_ambient(U,v,x2,u1,owned_cast_x(U,v,x1,x2,u1,ex,o1)),
    owned_to_ambient(U,v,x2,u2,o2))

def owned_same_carrier(-U: Data, +v: Vertex.Code<U>,
    inj: Ambient.Injective(Vertex.Carrier(U,v),U,Vertex.embedding(U,v)),
    +x1: Vertex.Carrier(U,v), +x2: Vertex.Carrier(U,v), -u1: U, -u2: U,
    eu: {u1 == u2 : U},
    o1: CarrierOwned(U,v,x1,u1),
    o2: CarrierOwned(U,v,x2,u2)) -> {x1 == x2 : Vertex.Carrier(U,v)}:
  Structural.member_same_carrier(U,v,inj,u2,x1,x2,
    owned_to_ambient(U,v,x1,u2,owned_cast_u(U,v,x1,u1,u2,eu,o1)),
    owned_to_ambient(U,v,x2,u2,o2))

def vertex_live(-U: Data, +v: Vertex.Code<U>, valid: Vertex.Valid(U,v)) ->
    Fn.Realizes(Vertex.Carrier(U,v),U,Vertex.embedding(U,v)):
  match valid:
    case (live,inj): live

def vertex_inj(-U: Data, +v: Vertex.Code<U>, valid: Vertex.Valid(U,v)) ->
    Ambient.Injective(Vertex.Carrier(U,v),U,Vertex.embedding(U,v)):
  match valid:
    case (live,inj): inj

# Restricted relation span carrying live ambient values and tuple link keys.
type RestrictedLink<-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>> is Data:
  RestrictedLink{
    +left: Vertex.Carrier(U,src),
    +right: Vertex.Carrier(U,dst),
    +left_u: U,
    +right_u: U,
    +left_owned: CarrierOwned(U,src,left,left_u),
    +right_owned: CarrierOwned(U,dst,right,right_u),
    +in_rel: Structural.Member<Pair.LinkPair<U,U>,rel,Pair.LinkPair{left_u,right_u}>
  }

def rlink_left(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    l: RestrictedLink<U,src,dst,rel>) -> Vertex.Carrier(U,src):
  match l:
    case RestrictedLink{a,b,au,bu,oa,ob,ir}: a

def rlink_right(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    l: RestrictedLink<U,src,dst,rel>) -> Vertex.Carrier(U,dst):
  match l:
    case RestrictedLink{a,b,au,bu,oa,ob,ir}: b

def rlink_pair(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    l: RestrictedLink<U,src,dst,rel>) ->
    Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>:
  match l:
    case RestrictedLink{a,b,au,bu,oa,ob,ir}: Pair.LinkPair{a,b}

def with_rlink(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    -C: RestrictedLink<U,src,dst,rel> -> Type,
    l: RestrictedLink<U,src,dst,rel>,
    k: @+a: Vertex.Carrier(U,src) -> @+b: Vertex.Carrier(U,dst) ->
       @+au: U -> @+bu: U ->
       @+oa: CarrierOwned(U,src,a,au) ->
       @+ob: CarrierOwned(U,dst,b,bu) ->
       @+ir: Structural.Member<Pair.LinkPair<U,U>,rel,Pair.LinkPair{au,bu}> ->
       C(RestrictedLink{a,b,au,bu,oa,ob,ir})) -> C(l):
  match l:
    case RestrictedLink{a,b,au,bu,oa,ob,ir}: k(a,b,au,bu,oa,ob,ir)

def make_rlink(-U: Data, +src: Vertex.Code<U>, +dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    +au: U, +bu: U,
    ma: Structural.Member<U,src,au>,
    mb: Structural.Member<U,dst,bu>,
    ir: Structural.Member<Pair.LinkPair<U,U>,rel,Pair.LinkPair{au,bu}>) ->
    RestrictedLink<U,src,dst,rel>:
  match ma:
    case Structural.Member{a,oa}:
      match mb:
        case Structural.Member{b,ob}:
          RestrictedLink{a,b,au,bu,
            owned_from_ambient(U,src,a,au,oa),
            owned_from_ambient(U,dst,b,bu,ob),
            ir}

def rel_span(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>) ->
    Raw.Code<Vertex.Carrier(U,src),Vertex.Carrier(U,dst),RestrictedLink<U,src,dst,rel>>:
  Raw.Code{Fn.Code{rlink_left(U,src,dst,rel)},Fn.Code{rlink_right(U,src,dst,rel)}}

def rel_key(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>) ->
    Fn.Code<RestrictedLink<U,src,dst,rel>,Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>>:
  Fn.Code{rlink_pair(U,src,dst,rel)}

def rel_respect_at(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    +x: RestrictedLink<U,src,dst,rel>, +y: RestrictedLink<U,src,dst,rel>,
    +same: {rlink_pair(U,src,dst,rel,x) == rlink_pair(U,src,dst,rel,y) :
      Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>}) ->
    Ends.Ends<Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
      RestrictedLink<U,src,dst,rel>,RestrictedLink<U,src,dst,rel>,
      rel_span(U,src,dst,rel),rel_span(U,src,dst,rel),x,y>:
  match x y:
    case RestrictedLink{a1,b1,au1,bu1,oa1,ob1,ir1} RestrictedLink{a2,b2,au2,bu2,oa2,ob2,ir2}:
      Ends.Ends{
        Equal.cong(Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
          Vertex.Carrier(U,src),
          Pair.left(Vertex.Carrier(U,src),Vertex.Carrier(U,dst)),
          Pair.LinkPair{a1,b1},Pair.LinkPair{a2,b2},same),
        Equal.cong(Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
          Vertex.Carrier(U,dst),
          Pair.right(Vertex.Carrier(U,src),Vertex.Carrier(U,dst)),
          Pair.LinkPair{a1,b1},Pair.LinkPair{a2,b2},same)
      }

def rel_key_valid(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>) ->
    Key.Valid(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
      RestrictedLink<U,src,dst,rel>,
      Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
      rel_span(U,src,dst,rel),rel_key(U,src,dst,rel)):
  ((l => (rlink_left(U,src,dst,rel,l),{==}),
    l => (rlink_right(U,src,dst,rel,l),{==})),
   (l => (rlink_pair(U,src,dst,rel,l),{==}),
    x => y => same => rel_respect_at(U,src,dst,rel,x,y,same)))

def inv_rel_respect_at(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    +x: RestrictedLink<U,src,dst,rel>, +y: RestrictedLink<U,src,dst,rel>,
    +same: {rlink_pair(U,src,dst,rel,x) == rlink_pair(U,src,dst,rel,y) :
      Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>}) ->
    Ends.Ends<Vertex.Carrier(U,dst),Vertex.Carrier(U,src),
      RestrictedLink<U,src,dst,rel>,RestrictedLink<U,src,dst,rel>,
      Raw.inverse(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
        RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel)),
      Raw.inverse(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
        RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel)),
      x,y>:
  match x y:
    case RestrictedLink{a1,b1,au1,bu1,oa1,ob1,ir1} RestrictedLink{a2,b2,au2,bu2,oa2,ob2,ir2}:
      Ends.Ends{
        Equal.cong(Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
          Vertex.Carrier(U,dst),
          Pair.right(Vertex.Carrier(U,src),Vertex.Carrier(U,dst)),
          Pair.LinkPair{a1,b1},Pair.LinkPair{a2,b2},same),
        Equal.cong(Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
          Vertex.Carrier(U,src),
          Pair.left(Vertex.Carrier(U,src),Vertex.Carrier(U,dst)),
          Pair.LinkPair{a1,b1},Pair.LinkPair{a2,b2},same)
      }

def inv_rel_key_valid(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>) ->
    Key.Valid(Vertex.Carrier(U,dst),Vertex.Carrier(U,src),
      RestrictedLink<U,src,dst,rel>,
      Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
      Raw.inverse(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
        RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel)),
      rel_key(U,src,dst,rel)):
  ((l => (rlink_right(U,src,dst,rel,l),{==}),
    l => (rlink_left(U,src,dst,rel,l),{==})),
   (l => (rlink_pair(U,src,dst,rel,l),{==}),
    x => y => same => inv_rel_respect_at(U,src,dst,rel,x,y,same)))

def rel_edge(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>) -> Packet.Edge<U,src,dst>:
  Packet.Edge{
    RestrictedLink<U,src,dst,rel>,
    Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
    rel_span(U,src,dst,rel),
    rel_key(U,src,dst,rel)
  }

def inv_rel_edge(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>) -> Packet.Edge<U,dst,src>:
  Packet.Edge{
    RestrictedLink<U,src,dst,rel>,
    Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
    Raw.inverse(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
      RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel)),
    rel_key(U,src,dst,rel)
  }

def comp_rel_edge(-U: Data, -a: Vertex.Code<U>, -b: Vertex.Code<U>, -c: Vertex.Code<U>,
    -rel1: Vertex.Code<Pair.LinkPair<U,U>>, -rel2: Vertex.Code<Pair.LinkPair<U,U>>) ->
    Packet.Edge<U,a,c>:
  Packet.Edge{
    Key.Pullback<Vertex.Carrier(U,a),Vertex.Carrier(U,b),Vertex.Carrier(U,c),
      RestrictedLink<U,a,b,rel1>,RestrictedLink<U,b,c,rel2>,
      rel_span(U,a,b,rel1),rel_span(U,b,c,rel2)>,
    Pair.LinkPair<
      Pair.LinkPair<Vertex.Carrier(U,a),Vertex.Carrier(U,b)>,
      Pair.LinkPair<Vertex.Carrier(U,b),Vertex.Carrier(U,c)>>,
    Key.composition(Vertex.Carrier(U,a),Vertex.Carrier(U,b),Vertex.Carrier(U,c),
      RestrictedLink<U,a,b,rel1>,RestrictedLink<U,b,c,rel2>,
      rel_span(U,a,b,rel1),rel_span(U,b,c,rel2)),
    Key.pullback_key(Vertex.Carrier(U,a),Vertex.Carrier(U,b),Vertex.Carrier(U,c),
      RestrictedLink<U,a,b,rel1>,RestrictedLink<U,b,c,rel2>,
      Pair.LinkPair<Vertex.Carrier(U,a),Vertex.Carrier(U,b)>,
      Pair.LinkPair<Vertex.Carrier(U,b),Vertex.Carrier(U,c)>,
      rel_span(U,a,b,rel1),rel_span(U,b,c,rel2),
      rel_key(U,a,b,rel1),rel_key(U,b,c,rel2))
  }

def inclusion_respect_at(-U: Data, +src: Vertex.Code<U>, +dst: Vertex.Code<U>,
    +x: InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>,
    +y: InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>,
    +same: {InclNorm.identity(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst),x) ==
      InclNorm.identity(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst),y) :
      Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>}) ->
    Ends.Ends<Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
      InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>,
      InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>,
      InclNorm.span(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)),
      InclNorm.span(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)),
      x,y>:
  match x y:
    case InclNorm.Link{a1,b1,l1} InclNorm.Link{a2,b2,l2}:
      Ends.Ends{
        Equal.cong(Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
          Vertex.Carrier(U,src),
          Pair.left(Vertex.Carrier(U,src),Vertex.Carrier(U,dst)),
          Pair.LinkPair{a1,b1},Pair.LinkPair{a2,b2},same),
        Equal.cong(Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
          Vertex.Carrier(U,dst),
          Pair.right(Vertex.Carrier(U,src),Vertex.Carrier(U,dst)),
          Pair.LinkPair{a1,b1},Pair.LinkPair{a2,b2},same)
      }

def inclusion_key_valid(-U: Data, +src: Vertex.Code<U>, +dst: Vertex.Code<U>) ->
    Key.Valid(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
      InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>,
      Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
      InclNorm.span(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)),
      InclNorm.key(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst))):
  (InclNorm.valid(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)),
   (x => (InclNorm.identity(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst),x),{==}),
    x => y => same => inclusion_respect_at(U,src,dst,x,y,same)))

def inclusion_edge(-U: Data, +src: Vertex.Code<U>, +dst: Vertex.Code<U>) -> Packet.Edge<U,src,dst>:
  Packet.Edge{
    InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>,
    Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
    InclNorm.span(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)),
    InclNorm.key(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst))
  }

# Structural role edges and arrows on Configuration<n,U>.
def head_edge(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) ->
    Packet.Edge<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),Structural.head_at(n,U,s,d)>:
  rel_edge(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
    Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))

def parent_edge(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) ->
    Packet.Edge<U,Structural.head_at(n,U,s,d),Structural.head_at(n,U,s,parent_or_self(n,m,d))>:
  inv_rel_edge(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
    Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))

def deref_edge(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) ->
    Packet.Edge<U,Structural.head_at(n,U,s,d),Structural.head_at(n,U,s,target_or_self(n,m,d))>:
  rel_edge(U,Structural.head_at(n,U,s,d),
    Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))

def target_edge(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) ->
    Packet.Edge<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),Structural.head_at(n,U,s,target_or_self(n,m,d))>:
  comp_rel_edge(U,
    Structural.head_at(n,U,s,parent_or_self(n,m,d)),
    Structural.head_at(n,U,s,d),
    Structural.head_at(n,U,s,target_or_self(n,m,d)),
    Structural.contains_at(n,U,s,d),
    Structural.deref_at(n,U,s,d))

def head_arrow(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) -> Arrow.Code<U>:
  Packet.edge(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
    Structural.head_at(n,U,s,d),head_edge(n,U,m,s,d))

def parent_arrow(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) -> Arrow.Code<U>:
  Packet.edge(U,Structural.head_at(n,U,s,d),
    Structural.head_at(n,U,s,parent_or_self(n,m,d)),parent_edge(n,U,m,s,d))

def deref_arrow(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) -> Arrow.Code<U>:
  Packet.edge(U,Structural.head_at(n,U,s,d),
    Structural.head_at(n,U,s,target_or_self(n,m,d)),deref_edge(n,U,m,s,d))

def target_arrow(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) -> Arrow.Code<U>:
  Packet.edge(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
    Structural.head_at(n,U,s,target_or_self(n,m,d)),target_edge(n,U,m,s,d))

def head_packet(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) -> Packet.Unary<U>:
  Packet.Unary{Structural.head_at(n,U,s,parent_or_self(n,m,d)),
    Structural.head_at(n,U,s,d),head_edge(n,U,m,s,d)}

def parent_packet(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) -> Packet.Unary<U>:
  Packet.Unary{Structural.head_at(n,U,s,d),
    Structural.head_at(n,U,s,parent_or_self(n,m,d)),parent_edge(n,U,m,s,d)}

def deref_packet(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) -> Packet.Unary<U>:
  Packet.Unary{Structural.head_at(n,U,s,d),
    Structural.head_at(n,U,s,target_or_self(n,m,d)),deref_edge(n,U,m,s,d)}

def target_packet(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) -> Packet.Unary<U>:
  Packet.Unary{Structural.head_at(n,U,s,parent_or_self(n,m,d)),
    Structural.head_at(n,U,s,target_or_self(n,m,d)),target_edge(n,U,m,s,d)}

def inverse_packet(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) -> Packet.Opposite<U>:
  Packet.Opposite{Structural.head_at(n,U,s,parent_or_self(n,m,d)),
    Structural.head_at(n,U,s,d),head_edge(n,U,m,s,d),parent_edge(n,U,m,s,d)}

def triangle_packet(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) -> Packet.Triangle<U>:
  Packet.Triangle{
    Structural.head_at(n,U,s,parent_or_self(n,m,d)),
    Structural.head_at(n,U,s,d),
    Structural.head_at(n,U,s,target_or_self(n,m,d)),
    head_edge(n,U,m,s,d),
    deref_edge(n,U,m,s,d),
    target_edge(n,U,m,s,d)
  }

def key_packet(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n)) -> Packet.FanOut<U,2n>:
  PairPacket.packet(U,
    Structural.head_at(n,U,s,d),
    Structural.head_at(n,U,s,parent_or_self(n,m,d)),
    Structural.head_at(n,U,s,target_or_self(n,m,d)),
    RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
    RestrictedLink<U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
    Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
    Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>,
    Raw.inverse(
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
      rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
    rel_span(U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
    rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
    rel_key(U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))

def ordinary_slot_arrow(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), -P: Data, -R: Data, slot: Slots.MapSlots<P,R>) -> Arrow.Code<U>:
  match slot:
    case Slots.HeadMap{p}: head_arrow(n,U,m,s,d)
    case Slots.ParentMap{p}: parent_arrow(n,U,m,s,d)
    case Slots.DereferenceMap{r}: deref_arrow(n,U,m,s,d)
    case Slots.TargetMap{p,r}: target_arrow(n,U,m,s,d)

def ordinary_arrow(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d>) -> Arrow.Code<U>:
  match map:
    case Family.MapBox{slot}:
      ordinary_slot_arrow(n,U,m,s,d,
        Slots.Enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)))),
        slot)

def incl_src_decl(+n: Nat, +m: Core.Core<n>, +c: Index.At(n),
    +selected: Maybe<&2,Index.At(n)>,
    +slot: FamOcc.Selected(Index.At(n),Core.row_fn(n,m),c,selected)) -> Index.At(n):
  Roles.source_inclusion(Index.At(n),Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),
    x => sl => Canonical.vertex(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),x,sl),
    c,selected,slot)

def incl_dst_decl(+n: Nat, +m: Core.Core<n>, +c: Index.At(n),
    +selected: Maybe<&2,Index.At(n)>,
    +slot: FamOcc.Selected(Index.At(n),Core.row_fn(n,m),c,selected)) -> Index.At(n):
  Roles.target_inclusion(Index.At(n),Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),
    x => sl => Canonical.vertex(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),x,sl),
    c,selected,slot)

def inclusion_packet(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +c: Index.At(n), +sbox: FamOcc.SelectedBox<Index.At(n),Core.row_fn(n,m),c>) -> Packet.Unary<U>:
  match sbox:
    case FamOcc.SelectedBox{slot}:
      +src_d: Index.At(n) = incl_src_decl(n,m,c,Core.row_super(n,m,c),slot)
      +dst_d: Index.At(n) = incl_dst_decl(n,m,c,Core.row_super(n,m,c),slot)
      Packet.Unary{
        Structural.head_at(n,U,s,src_d),
        Structural.head_at(n,U,s,dst_d),
        inclusion_edge(U,Structural.head_at(n,U,s,src_d),Structural.head_at(n,U,s,dst_d))
      }

def inclusion_arrow(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +c: Index.At(n), +sbox: FamOcc.SelectedBox<Index.At(n),Core.row_fn(n,m),c>) -> Arrow.Code<U>:
  match sbox:
    case FamOcc.SelectedBox{slot}:
      +src_d: Index.At(n) = incl_src_decl(n,m,c,Core.row_super(n,m,c),slot)
      +dst_d: Index.At(n) = incl_dst_decl(n,m,c,Core.row_super(n,m,c),slot)
      Packet.edge(U,
        Structural.head_at(n,U,s,src_d),
        Structural.head_at(n,U,s,dst_d),
        inclusion_edge(U,Structural.head_at(n,U,s,src_d),Structural.head_at(n,U,s,dst_d)))

def interpret_edge(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    e: FamOcc.MapId<Index.At(n),Core.core_family(n,m)>) -> Arrow.Code<U>:
  match e:
    case FamOcc.Ordinary{d,map}: ordinary_arrow(n,U,m,s,d,map)
    case FamOcc.Inclusion{c,sbox}: inclusion_arrow(n,U,m,s,c,sbox)

# [impl->req~clafer-structural-satisfaction~1]
def interpret_code(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>) ->
    Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>>:
  Graph.Code{Fn.Code{Structural.head_fn_at(n,U,s)},Fn.Code{interpret_edge(n,U,m,s)}}

def interpret_edge_endpoints(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +e: FamOcc.MapId<Index.At(n),Core.core_family(n,m)>) ->
    Graph.EdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,
      LocalBank.graph(Index.At(n),Core.core_family(n,m)),
      Binding.shape(U),interpret_code(n,U,m,s),e):
  match e:
    case FamOcc.Ordinary{d,Family.MapBox{slot}}:
      match slot:
        case Slots.HeadMap{p}: (head_arrow(n,U,m,s,d),({==},({==},{==})))
        case Slots.ParentMap{p}: (parent_arrow(n,U,m,s,d),({==},({==},{==})))
        case Slots.DereferenceMap{r}: (deref_arrow(n,U,m,s,d),({==},({==},{==})))
        case Slots.TargetMap{p,r}: (target_arrow(n,U,m,s,d),({==},({==},{==})))
    case FamOcc.Inclusion{c,FamOcc.SelectedBox{slot}}:
      (inclusion_arrow(n,U,m,s,c,FamOcc.SelectedBox{slot}),({==},({==},{==})))

def interpret_graph_valid(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>) ->
    Graph.Valid(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,
      LocalBank.graph(Index.At(n),Core.core_family(n,m)),
      Binding.shape(U),interpret_code(n,U,m,s)):
  (d => (Structural.head_at(n,U,s,d),{==}),
   e => interpret_edge_endpoints(n,U,m,s,e))

def head_arrow_valid(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    vp: Vertex.Valid(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    vd: Vertex.Valid(U,Structural.head_at(n,U,s,d))) ->
    Arrow.Valid(U,head_arrow(n,U,m,s,d)):
  Arrow.admit(U,
    Structural.head_at(n,U,s,parent_or_self(n,m,d)),
    Structural.head_at(n,U,s,d),
    RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
    Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
    rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
    rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
    vp,vd,
    rel_key_valid(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))

def parent_arrow_valid(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    vd: Vertex.Valid(U,Structural.head_at(n,U,s,d)),
    vp: Vertex.Valid(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))) ->
    Arrow.Valid(U,parent_arrow(n,U,m,s,d)):
  Arrow.admit(U,
    Structural.head_at(n,U,s,d),
    Structural.head_at(n,U,s,parent_or_self(n,m,d)),
    RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
    Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
    Raw.inverse(
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
      rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
    rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
    vd,vp,
    inv_rel_key_valid(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))

def deref_arrow_valid(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    vd: Vertex.Valid(U,Structural.head_at(n,U,s,d)),
    vt: Vertex.Valid(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))) ->
    Arrow.Valid(U,deref_arrow(n,U,m,s,d)):
  Arrow.admit(U,
    Structural.head_at(n,U,s,d),
    Structural.head_at(n,U,s,target_or_self(n,m,d)),
    RestrictedLink<U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
    Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>,
    rel_span(U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
    rel_key(U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
    vd,vt,
    rel_key_valid(U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))

def target_arrow_valid(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    vp: Vertex.Valid(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    vt: Vertex.Valid(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))) ->
    Arrow.Valid(U,target_arrow(n,U,m,s,d)):
  +va: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  +vb: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +vc: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
  +r1: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
  +r2: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,d)
  Arrow.admit(U,va,vc,
    Key.Pullback<Vertex.Carrier(U,va),Vertex.Carrier(U,vb),Vertex.Carrier(U,vc),
      RestrictedLink<U,va,vb,r1>,RestrictedLink<U,vb,vc,r2>,
      rel_span(U,va,vb,r1),rel_span(U,vb,vc,r2)>,
    Pair.LinkPair<
      Pair.LinkPair<Vertex.Carrier(U,va),Vertex.Carrier(U,vb)>,
      Pair.LinkPair<Vertex.Carrier(U,vb),Vertex.Carrier(U,vc)>>,
    Key.composition(Vertex.Carrier(U,va),Vertex.Carrier(U,vb),Vertex.Carrier(U,vc),
      RestrictedLink<U,va,vb,r1>,RestrictedLink<U,vb,vc,r2>,
      rel_span(U,va,vb,r1),rel_span(U,vb,vc,r2)),
    Key.pullback_key(Vertex.Carrier(U,va),Vertex.Carrier(U,vb),Vertex.Carrier(U,vc),
      RestrictedLink<U,va,vb,r1>,RestrictedLink<U,vb,vc,r2>,
      Pair.LinkPair<Vertex.Carrier(U,va),Vertex.Carrier(U,vb)>,
      Pair.LinkPair<Vertex.Carrier(U,vb),Vertex.Carrier(U,vc)>,
      rel_span(U,va,vb,r1),rel_span(U,vb,vc,r2),
      rel_key(U,va,vb,r1),rel_key(U,vb,vc,r2)),
    vp,vt,
    Key.pullback_valid(Vertex.Carrier(U,va),Vertex.Carrier(U,vb),Vertex.Carrier(U,vc),
      RestrictedLink<U,va,vb,r1>,RestrictedLink<U,vb,vc,r2>,
      Pair.LinkPair<Vertex.Carrier(U,va),Vertex.Carrier(U,vb)>,
      Pair.LinkPair<Vertex.Carrier(U,vb),Vertex.Carrier(U,vc)>,
      rel_span(U,va,vb,r1),rel_span(U,vb,vc,r2),
      rel_key(U,va,vb,r1),rel_key(U,vb,vc,r2),
      rel_key_valid(U,va,vb,r1),rel_key_valid(U,vb,vc,r2)))

def inclusion_arrow_valid(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +c: Index.At(n), +sbox: FamOcc.SelectedBox<Index.At(n),Core.row_fn(n,m),c>,
    adm1: Structural.Admitted(n,U,s), adm2: Structural.Admitted(n,U,s)) ->
    Arrow.Valid(U,inclusion_arrow(n,U,m,s,c,sbox)):
  match sbox:
    case FamOcc.SelectedBox{slot}:
      +src_d: Index.At(n) = incl_src_decl(n,m,c,Core.row_super(n,m,c),slot)
      +dst_d: Index.At(n) = incl_dst_decl(n,m,c,Core.row_super(n,m,c),slot)
      +vsrc: Vertex.Code<U> = Structural.head_at(n,U,s,src_d)
      +vdst: Vertex.Code<U> = Structural.head_at(n,U,s,dst_d)
      Arrow.admit(U,vsrc,vdst,
        InclNorm.Link<U,Vertex.Carrier(U,vsrc),Vertex.Carrier(U,vdst),Vertex.embedding(U,vsrc),Vertex.embedding(U,vdst)>,
        Pair.LinkPair<Vertex.Carrier(U,vsrc),Vertex.Carrier(U,vdst)>,
        InclNorm.span(U,Vertex.Carrier(U,vsrc),Vertex.Carrier(U,vdst),Vertex.embedding(U,vsrc),Vertex.embedding(U,vdst)),
        InclNorm.key(U,Vertex.Carrier(U,vsrc),Vertex.Carrier(U,vdst),Vertex.embedding(U,vsrc),Vertex.embedding(U,vdst)),
        adm1(src_d),adm2(dst_d),
        inclusion_key_valid(U,vsrc,vdst))

def interpret_arrow_valid(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +e: FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
    adm1: Structural.Admitted(n,U,s), adm2: Structural.Admitted(n,U,s)) ->
    Arrow.Valid(U,interpret_edge(n,U,m,s,e)):
  match e:
    case FamOcc.Ordinary{d,Family.MapBox{slot}}:
      match slot:
        case Slots.HeadMap{p}: head_arrow_valid(n,U,m,s,d,adm1(parent_or_self(n,m,d)),adm2(d))
        case Slots.ParentMap{p}: parent_arrow_valid(n,U,m,s,d,adm1(d),adm2(parent_or_self(n,m,d)))
        case Slots.DereferenceMap{r}: deref_arrow_valid(n,U,m,s,d,adm1(d),adm2(target_or_self(n,m,d)))
        case Slots.TargetMap{p,r}: target_arrow_valid(n,U,m,s,d,adm1(parent_or_self(n,m,d)),adm2(target_or_self(n,m,d)))
    case FamOcc.Inclusion{c,sbox}:
      inclusion_arrow_valid(n,U,m,s,c,sbox,adm1,adm2)

def interpret_admitted(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    adm_v: Structural.Admitted(n,U,s),
    adm_e1: Structural.Admitted(n,U,s),
    adm_e2: Structural.Admitted(n,U,s)) ->
    Binding.Valid(U,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      LocalBank.graph(Index.At(n),Core.core_family(n,m)),interpret_code(n,U,m,s)):
  (interpret_graph_valid(n,U,m,s),
   (d => (Structural.head_at(n,U,s,d),({==},adm_v(d))),
    e => (interpret_edge(n,U,m,s,e),({==},interpret_arrow_valid(n,U,m,s,e,adm_e1,adm_e2)))))

# Set-valuedness of ordinary maps (Interpretation.lean & Bridge.lean).
def rel_set_valued_eq(-U: Data, +src: Vertex.Code<U>, +dst: Vertex.Code<U>,
    +rel: Vertex.Code<Pair.LinkPair<U,U>>,
    +bx: Vertex.Box<RestrictedLink<U,src,dst,rel>>,
    +by: Vertex.Box<RestrictedLink<U,src,dst,rel>>,
    ea: {rlink_left(U,src,dst,rel,Vertex.unbox(RestrictedLink<U,src,dst,rel>,bx)) ==
         rlink_left(U,src,dst,rel,Vertex.unbox(RestrictedLink<U,src,dst,rel>,by)) : Vertex.Carrier(U,src)},
    eb: {rlink_right(U,src,dst,rel,Vertex.unbox(RestrictedLink<U,src,dst,rel>,bx)) ==
         rlink_right(U,src,dst,rel,Vertex.unbox(RestrictedLink<U,src,dst,rel>,by)) : Vertex.Carrier(U,dst)}) ->
    {Vertex.Box{rlink_pair(U,src,dst,rel,Vertex.unbox(RestrictedLink<U,src,dst,rel>,bx))} ==
     Vertex.Box{rlink_pair(U,src,dst,rel,Vertex.unbox(RestrictedLink<U,src,dst,rel>,by))} :
     Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>>}:
  match bx by:
    case Vertex.Box{RestrictedLink{a1,b1,au1,bu1,oa1,ob1,ir1}} Vertex.Box{RestrictedLink{a2,b2,au2,bu2,oa2,ob2,ir2}}:
      Equal.cong(
        Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
        Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>>,
        z => Vertex.Box{z},
        Pair.LinkPair{a1,b1},Pair.LinkPair{a2,b2},
        Pair.ext(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),a1,a2,b1,b2,ea,eb))

def rel_set_valued_at(-U: Data, +src: Vertex.Code<U>, +dst: Vertex.Code<U>,
    +rel: Vertex.Code<Pair.LinkPair<U,U>>,
    +bx: Vertex.Box<RestrictedLink<U,src,dst,rel>>,
    +by: Vertex.Box<RestrictedLink<U,src,dst,rel>>,
    +ends: Ends.Ends<Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
      Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Arrow.wrap_span(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
        RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel)),
      Arrow.wrap_span(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
        RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel)),
      bx,by>) ->
    Key.Same(Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>>,
      Arrow.wrap_key(RestrictedLink<U,src,dst,rel>,
        Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
        rel_key(U,src,dst,rel)),
      bx,by):
  rel_set_valued_eq(U,src,dst,rel,bx,by,
    InclNorm.source_eq(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
      Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Arrow.wrap_span(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
        RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel)),
      Arrow.wrap_span(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
        RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel)),
      bx,by,ends),
    InclNorm.target_eq(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
      Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Arrow.wrap_span(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
        RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel)),
      Arrow.wrap_span(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
        RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel)),
      bx,by,ends))

def inv_rel_set_valued_at(-U: Data, +src: Vertex.Code<U>, +dst: Vertex.Code<U>,
    +rel: Vertex.Code<Pair.LinkPair<U,U>>,
    +bx: Vertex.Box<RestrictedLink<U,src,dst,rel>>,
    +by: Vertex.Box<RestrictedLink<U,src,dst,rel>>,
    +ends: Ends.Ends<Vertex.Carrier(U,dst),Vertex.Carrier(U,src),
      Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Arrow.wrap_span(Vertex.Carrier(U,dst),Vertex.Carrier(U,src),
        RestrictedLink<U,src,dst,rel>,
        Raw.inverse(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
          RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel))),
      Arrow.wrap_span(Vertex.Carrier(U,dst),Vertex.Carrier(U,src),
        RestrictedLink<U,src,dst,rel>,
        Raw.inverse(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
          RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel))),
      bx,by>) ->
    Key.Same(Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>>,
      Arrow.wrap_key(RestrictedLink<U,src,dst,rel>,
        Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
        rel_key(U,src,dst,rel)),
      bx,by):
  rel_set_valued_eq(U,src,dst,rel,bx,by,
    InclNorm.target_eq(Vertex.Carrier(U,dst),Vertex.Carrier(U,src),
      Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Arrow.wrap_span(Vertex.Carrier(U,dst),Vertex.Carrier(U,src),
        RestrictedLink<U,src,dst,rel>,
        Raw.inverse(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
          RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel))),
      Arrow.wrap_span(Vertex.Carrier(U,dst),Vertex.Carrier(U,src),
        RestrictedLink<U,src,dst,rel>,
        Raw.inverse(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
          RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel))),
      bx,by,ends),
    InclNorm.source_eq(Vertex.Carrier(U,dst),Vertex.Carrier(U,src),
      Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Arrow.wrap_span(Vertex.Carrier(U,dst),Vertex.Carrier(U,src),
        RestrictedLink<U,src,dst,rel>,
        Raw.inverse(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
          RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel))),
      Arrow.wrap_span(Vertex.Carrier(U,dst),Vertex.Carrier(U,src),
        RestrictedLink<U,src,dst,rel>,
        Raw.inverse(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
          RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel))),
      bx,by,ends))

def head_set_valued(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n)) -> Dispatch.set_valued(U,head_packet(n,U,m,s,d)):
  bx => by => ends =>
    rel_set_valued_at(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),bx,by,ends)

def parent_set_valued(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n)) -> Dispatch.set_valued(U,parent_packet(n,U,m,s,d)):
  bx => by => ends =>
    inv_rel_set_valued_at(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),bx,by,ends)

def deref_set_valued(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n)) -> Dispatch.set_valued(U,deref_packet(n,U,m,s,d)):
  bx => by => ends =>
    rel_set_valued_at(U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d),bx,by,ends)

def cast_pair_member(-U: Data, -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    -a1: U, -b1: U, -a2: U, -b2: U,
    ea: {a1 == a2 : U}, eb: {b1 == b2 : U},
    mem: Structural.Member<Pair.LinkPair<U,U>,rel,Pair.LinkPair{a1,b1}>) ->
    Structural.Member<Pair.LinkPair<U,U>,rel,Pair.LinkPair{a2,b2}>:
  Structural.member_cast_u(Pair.LinkPair<U,U>,rel,
    Pair.LinkPair{a1,b1},Pair.LinkPair{a2,b2},
    Pair.ext(U,U,a1,a2,b1,b2,ea,eb),mem)

def target_set_valued_step(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    keys: Structural.Keys(n,U,m,s),
    inj_d: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d))),
    +l1: RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
    +r1: RestrictedLink<U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
    +l2: RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
    +r2: RestrictedLink<U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
    +m1: {rlink_right(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),l1) ==
      rlink_left(U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d),r1) :
      Vertex.Carrier(U,Structural.head_at(n,U,s,d))},
    +m2: {rlink_right(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),l2) ==
      rlink_left(U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d),r2) :
      Vertex.Carrier(U,Structural.head_at(n,U,s,d))},
    +ep: {rlink_left(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),l1) ==
      rlink_left(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),l2) :
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))},
    +et: {rlink_right(U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d),r1) ==
      rlink_right(U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d),r2) :
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))}) ->
    {Vertex.Box{Pair.LinkPair{
      rlink_pair(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),l1),
      rlink_pair(U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d),r1)}} ==
     Vertex.Box{Pair.LinkPair{
      rlink_pair(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),l2),
      rlink_pair(U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d),r2)}} :
     Vertex.Box<Pair.LinkPair<
      Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
      Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>>>}:
  match l1 r1 l2 r2:
    case RestrictedLink{p1,x1,pu1,xu1,op1,ox1,hpx1} RestrictedLink{x1b,t1,xu1b,tu1,ox1b,ot1,hxt1} RestrictedLink{p2,x2,pu2,xu2,op2,ox2,hpx2} RestrictedLink{x2b,t2,xu2b,tu2,ox2b,ot2,hxt2}:
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
      +ep_u: {pu2 == pu1 : U} = owned_same_u(U,vp,p2,p1,pu2,pu1,Equal.sym(Vertex.Carrier(U,vp),p1,p2,ep),op2,op1)
      +et_u: {tu2 == tu1 : U} = owned_same_u(U,vt,t2,t1,tu2,tu1,Equal.sym(Vertex.Carrier(U,vt),t1,t2,et),ot2,ot1)
      +em1_u: {xu1b == xu1 : U} = owned_same_u(U,vd,x1b,x1,xu1b,xu1,Equal.sym(Vertex.Carrier(U,vd),x1,x1b,m1),ox1b,ox1)
      +em2_u: {xu2b == xu2 : U} = owned_same_u(U,vd,x2b,x2,xu2b,xu2,Equal.sym(Vertex.Carrier(U,vd),x2,x2b,m2),ox2b,ox2)
      +hxt1_norm: Structural.InDeref(n,U,s,d,xu1,tu1) =
        cast_pair_member(U,Structural.deref_at(n,U,s,d),xu1b,tu1,xu1,tu1,em1_u,{==},hxt1)
      +hpx2_norm: Structural.InContains(n,U,s,d,pu1,xu2) =
        cast_pair_member(U,Structural.contains_at(n,U,s,d),pu2,xu2,pu1,xu2,ep_u,{==},hpx2)
      +hxt2_norm: Structural.InDeref(n,U,s,d,xu2,tu1) =
        cast_pair_member(U,Structural.deref_at(n,U,s,d),xu2b,tu2,xu2,tu1,em2_u,et_u,hxt2)
      +hx1: Structural.InHead(n,U,s,d,xu1) =
        Structural.Member{x1,owned_to_ambient(U,vd,x1,xu1,ox1)}
      +hx2: Structural.InHead(n,U,s,d,xu2) =
        Structural.Member{x2,owned_to_ambient(U,vd,x2,xu2,ox2)}
      +ex_u: {xu1 == xu2 : U} =
        Structural.keys_apply(n,U,m,s,keys,d,hk,pu1,tu1,xu1,xu2,hx1,hx2,hpx1,hxt1_norm,hpx2_norm,hxt2_norm)
      +ex: {x1 == x2 : Vertex.Carrier(U,vd)} =
        owned_same_carrier(U,vd,inj_d,x1,x2,xu1,xu2,ex_u,ox1,ox2)
      +exb: {x1b == x2b : Vertex.Carrier(U,vd)} =
        Equal.trans(Vertex.Carrier(U,vd),x1b,x1,x2b,
          Equal.sym(Vertex.Carrier(U,vd),x1,x1b,m1),
          Equal.trans(Vertex.Carrier(U,vd),x1,x2,x2b,ex,m2))
      Equal.cong(
        Pair.LinkPair<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
          Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>,
        Vertex.Box<Pair.LinkPair<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
          Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>>,
        z => Vertex.Box{z},
        Pair.LinkPair{Pair.LinkPair{p1,x1},Pair.LinkPair{x1b,t1}},
        Pair.LinkPair{Pair.LinkPair{p2,x2},Pair.LinkPair{x2b,t2}},
        Pair.ext(Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
          Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
          Pair.LinkPair{p1,x1},Pair.LinkPair{p2,x2},
          Pair.LinkPair{x1b,t1},Pair.LinkPair{x2b,t2},
          Pair.ext(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),p1,p2,x1,x2,ep,ex),
          Pair.ext(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),x1b,x2b,t1,t2,exb,et)))

def target_set_valued_eq(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    keys: Structural.Keys(n,U,m,s),
    inj_d: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d))),
    +bx: Vertex.Box<Key.Pullback<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
      RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
      rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
      rel_span(U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>>,
    +by: Vertex.Box<Key.Pullback<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
      RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
      rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
      rel_span(U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>>,
    +ep: {rlink_left(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),
            Key.first(
              Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
              Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
              Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
              RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
              RestrictedLink<U,Structural.head_at(n,U,s,d),
                Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
              rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
              rel_span(U,Structural.head_at(n,U,s,d),
                Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
              Vertex.unbox(Key.Pullback<
                Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
                Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
                Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
                RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                  Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
                RestrictedLink<U,Structural.head_at(n,U,s,d),
                  Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
                rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                  Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
                rel_span(U,Structural.head_at(n,U,s,d),
                  Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>,bx))) ==
          rlink_left(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),
            Key.first(
              Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
              Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
              Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
              RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
              RestrictedLink<U,Structural.head_at(n,U,s,d),
                Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
              rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
              rel_span(U,Structural.head_at(n,U,s,d),
                Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
              Vertex.unbox(Key.Pullback<
                Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
                Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
                Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
                RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                  Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
                RestrictedLink<U,Structural.head_at(n,U,s,d),
                  Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
                rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                  Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
                rel_span(U,Structural.head_at(n,U,s,d),
                  Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>,by))) :
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))},
    +et: {rlink_right(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d),
            Key.second(
              Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
              Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
              Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
              RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
              RestrictedLink<U,Structural.head_at(n,U,s,d),
                Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
              rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
              rel_span(U,Structural.head_at(n,U,s,d),
                Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
              Vertex.unbox(Key.Pullback<
                Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
                Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
                Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
                RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                  Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
                RestrictedLink<U,Structural.head_at(n,U,s,d),
                  Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
                rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                  Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
                rel_span(U,Structural.head_at(n,U,s,d),
                  Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>,bx))) ==
          rlink_right(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d),
            Key.second(
              Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
              Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
              Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
              RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
              RestrictedLink<U,Structural.head_at(n,U,s,d),
                Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
              rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
              rel_span(U,Structural.head_at(n,U,s,d),
                Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
              Vertex.unbox(Key.Pullback<
                Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
                Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
                Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
                RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                  Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
                RestrictedLink<U,Structural.head_at(n,U,s,d),
                  Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
                rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
                  Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
                rel_span(U,Structural.head_at(n,U,s,d),
                  Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>,by))) :
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))}) ->
    {Vertex.Box{Key.key_map(
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
      RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
      Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
      Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>,
      rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
      rel_span(U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
      rlink_pair(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
      rlink_pair(U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
      Vertex.unbox(Key.Pullback<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>,bx))} ==
     Vertex.Box{Key.key_map(
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
      RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
      Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
      Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>,
      rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
      rel_span(U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
      rlink_pair(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
      rlink_pair(U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
      Vertex.unbox(Key.Pullback<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>,by))} :
     Vertex.Box<Pair.LinkPair<
      Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
      Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>>>}:
  match bx by:
    case Vertex.Box{pb1} Vertex.Box{pb2}:
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
      +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
      +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,d)
      with_pullback(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
        RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
        rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd),
        z1 =>
          @+ep1: {rlink_left(U,vp,vd,rc,Key.first(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
                    RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
                    rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd),z1)) ==
                  rlink_left(U,vp,vd,rc,Key.first(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
                    RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
                    rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd),pb2)) : Vertex.Carrier(U,vp)} ->
          @+et1: {rlink_right(U,vd,vt,rd,Key.second(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
                    RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
                    rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd),z1)) ==
                  rlink_right(U,vd,vt,rd,Key.second(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
                    RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
                    rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd),pb2)) : Vertex.Carrier(U,vt)} ->
          {Vertex.Box{Key.key_map(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
            RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
            Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
            Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
            rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd),
            rlink_pair(U,vp,vd,rc),rlink_pair(U,vd,vt,rd),z1)} ==
           Vertex.Box{Key.key_map(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
            RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
            Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
            Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
            rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd),
            rlink_pair(U,vp,vd,rc),rlink_pair(U,vd,vt,rd),pb2)} :
           Vertex.Box<Pair.LinkPair<
            Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
            Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>>},
        pb1,l1 => r1 => m1 => ep1 => et1 =>
        with_pullback(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
          rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd),
          z2 =>
            @+ep2: {rlink_left(U,vp,vd,rc,l1) ==
                    rlink_left(U,vp,vd,rc,Key.first(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
                      RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
                      rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd),z2)) : Vertex.Carrier(U,vp)} ->
            @+et2: {rlink_right(U,vd,vt,rd,r1) ==
                    rlink_right(U,vd,vt,rd,Key.second(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
                      RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
                      rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd),z2)) : Vertex.Carrier(U,vt)} ->
            {Vertex.Box{Pair.LinkPair{rlink_pair(U,vp,vd,rc,l1),rlink_pair(U,vd,vt,rd,r1)}} ==
             Vertex.Box{Key.key_map(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
              RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
              Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
              Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
              rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd),
              rlink_pair(U,vp,vd,rc),rlink_pair(U,vd,vt,rd),z2)} :
             Vertex.Box<Pair.LinkPair<
              Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
              Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>>},
          pb2,l2 => r2 => m2 => ep2 => et2 =>
            target_set_valued_step(n,U,m,s,d,hk,keys,inj_d,l1,r1,l2,r2,m1,m2,ep2,et2))(ep1,et1))(ep,et)

def target_set_valued_at(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    keys: Structural.Keys(n,U,m,s),
    inj_d: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d))),
    +bx: Vertex.Box<Key.Pullback<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
      RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
      rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
      rel_span(U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>>,
    +by: Vertex.Box<Key.Pullback<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
      RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
      rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
      rel_span(U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>>,
    +ends: Ends.Ends<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<Key.Pullback<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>>,
      Vertex.Box<Key.Pullback<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Key.Pullback<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>,
        Key.composition(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Key.Pullback<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>,
        Key.composition(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
      bx,by>) ->
    Key.Same(
      Vertex.Box<Key.Pullback<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>>,
      Vertex.Box<Pair.LinkPair<
        Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
        Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>>>,
      Arrow.wrap_key(
        Key.Pullback<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))>,
        Pair.LinkPair<
          Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
          Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>>,
        Key.pullback_key(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
          Pair.LinkPair<Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
          rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
          rel_key(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
      bx,by):
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
  +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,d)
  target_set_valued_eq(n,U,m,s,d,hk,keys,inj_d,bx,by,
    InclNorm.source_eq(Vertex.Carrier(U,vp),Vertex.Carrier(U,vt),
      Vertex.Box<Key.Pullback<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
        RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
        rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd)>>,
      Vertex.Box<Key.Pullback<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
        RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
        rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd)>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vt),
        Key.Pullback<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
          rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd)>,
        Key.composition(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
          rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd))),
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vt),
        Key.Pullback<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
          rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd)>,
        Key.composition(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
          rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd))),
      bx,by,ends),
    InclNorm.target_eq(Vertex.Carrier(U,vp),Vertex.Carrier(U,vt),
      Vertex.Box<Key.Pullback<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
        RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
        rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd)>>,
      Vertex.Box<Key.Pullback<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
        RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
        rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd)>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vt),
        Key.Pullback<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
          rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd)>,
        Key.composition(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
          rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd))),
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vt),
        Key.Pullback<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
          rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd)>,
        Key.composition(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
          rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd))),
      bx,by,ends))

def target_set_valued(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    keys: Structural.Keys(n,U,m,s),
    adm: Structural.Admitted(n,U,s)) -> Dispatch.set_valued(U,target_packet(n,U,m,s,d)):
  bx => by => ends =>
    target_set_valued_at(n,U,m,s,d,hk,keys,
      vertex_inj(U,Structural.head_at(n,U,s,d),adm(d)),bx,by,ends)

# Inverse and Commutation laws on interpreted roles (Interpretation.lean).
def parent_inverse(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n)) -> Dispatch.inverse(U,inverse_packet(n,U,m,s,d)):
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
  Iso.refl(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
    Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
    Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
    Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
      RestrictedLink<U,vp,vd,rc>,
      Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc))),
    Arrow.wrap_key(RestrictedLink<U,vp,vd,rc>,
      Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
      rel_key(U,vp,vd,rc)))

def pb_matching(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
    -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>,
    +p: Key.Pullback<A,B,C,H,K,q,r>) ->
    Key.Matching(A,B,C,H,K,q,r,Key.first(A,B,C,H,K,q,r,p),Key.second(A,B,C,H,K,q,r,p)):
  match p:
    case Key.Pullback{h,k,m}: m

def unwrap_matching(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
    -bh: Vertex.Box<H>, -bk: Vertex.Box<K>,
    m: Key.Matching(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),bh,bk)) ->
    Key.Matching(A,B,C,H,K,q,r,Vertex.unbox(H,bh),Vertex.unbox(K,bk)):
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      m

def wrap_matching(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
    -h: H, -k: K,
    m: Key.Matching(A,B,C,H,K,q,r,h,k)) ->
    Key.Matching(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),Vertex.Box{h},Vertex.Box{k}):
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      m

def wrap_pb_to_box(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
    +p: Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>) ->
    Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>:
  +bh: Vertex.Box<H> =
    Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),p)
  +bk: Vertex.Box<K> =
    Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),p)
  Vertex.Box{Key.Pullback{
    Vertex.unbox(H,bh),
    Vertex.unbox(K,bk),
    unwrap_matching(A,B,C,H,K,q,r,bh,bk,
      pb_matching(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),p))}}

def box_to_wrap_pb(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
    +bp: Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>) ->
    Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>:
  +pb: Key.Pullback<A,B,C,H,K,q,r> = Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,bp)
  +h: H = Key.first(A,B,C,H,K,q,r,pb)
  +k: K = Key.second(A,B,C,H,K,q,r,pb)
  Key.Pullback{
    Vertex.Box{h},
    Vertex.Box{k},
    wrap_matching(A,B,C,H,K,q,r,h,k,pb_matching(A,B,C,H,K,q,r,pb))}

def wrap_pb_rel_code(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>) ->
    Iso.Code<Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
      Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>>:
  Iso.Code{x => y =>
    Pair.LinkPair<
      {Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x)) ==
       Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y)) : H},
      {Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x)) ==
       Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y)) : K}>}

def box_unbox_eq(-M: Data, bm: Vertex.Box<M>) -> {Vertex.Box{Vertex.unbox(M,bm)} == bm : Vertex.Box<M>}:
  match bm:
    case Vertex.Box{m}: {==}

def unbox_span_ends(-A: Data, -B: Data, -H: Data,
    +q: Raw.Code<A,B,H>, +bh: Vertex.Box<H>, +h: H,
    +eh: {Vertex.unbox(H,bh) == h : H}) ->
    Ends.Ends<A,B,Vertex.Box<H>,H,Arrow.wrap_span(A,B,H,q),q,bh,h>:
  match q:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      Ends.Ends{
        Equal.cong(H,A,s,Vertex.unbox(H,bh),h,eh),
        Equal.cong(H,B,t,Vertex.unbox(H,bh),h,eh)
      }

def box_span_ends(-A: Data, -C: Data, -M: Data,
    +qm: Raw.Code<A,C,M>, +m_val: M, +bm: Vertex.Box<M>,
    em: {Vertex.Box{m_val} == bm : Vertex.Box<M>}) ->
    Ends.Ends<A,C,M,Vertex.Box<M>,qm,Arrow.wrap_span(A,C,M,qm),m_val,bm>:
  match qm:
    case Raw.Code{Fn.Code{s},Fn.Code{t}}:
      +eu: {m_val == Vertex.unbox(M,bm) : M} =
        Equal.cong(Vertex.Box<M>,M,Vertex.unbox(M),Vertex.Box{m_val},bm,em)
      Ends.Ends{
        Equal.cong(M,A,s,m_val,Vertex.unbox(M,bm),eu),
        Equal.cong(M,C,t,m_val,Vertex.unbox(M,bm),eu)
      }

def wrap_pb_pair_ends(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
    +x: Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
    +y: Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
    ef: {Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
          Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x)) ==
         Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y)) : H},
    es: {Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
          Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x)) ==
         Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y)) : K}) ->
    Ends.Ends<A,C,
      Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
      Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
      Key.composition(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)),
      Arrow.wrap_span(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r)),
      x,y>:
  +pb: Key.Pullback<A,B,C,H,K,q,r> = Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y)
  Ends.ends_trans(A,C,
    Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
    Key.Pullback<A,B,C,H,K,q,r>,
    Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
    Key.composition(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)),
    Key.composition(A,B,C,H,K,q,r),
    Arrow.wrap_span(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r)),
    x,pb,y,
    Composition.outer_ends(A,B,C,Vertex.Box<H>,Vertex.Box<K>,H,K,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),q,r,
      x,pb,
      unbox_span_ends(A,B,H,q,
        Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x),
        Key.first(A,B,C,H,K,q,r,pb),ef),
      unbox_span_ends(B,C,K,r,
        Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x),
        Key.second(A,B,C,H,K,q,r,pb),es)),
    box_span_ends(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),
      pb,y,box_unbox_eq(Key.Pullback<A,B,C,H,K,q,r>,y)))

def wrap_pb_ends(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
    +x: Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>) ->
    Ends.Ends<A,C,
      Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
      Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
      Key.composition(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)),
      Arrow.wrap_span(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r)),
      x,wrap_pb_to_box(A,B,C,H,K,q,r,x)>:
  wrap_pb_pair_ends(A,B,C,H,K,q,r,x,wrap_pb_to_box(A,B,C,H,K,q,r,x),{==},{==})

def wrap_pb_back_rel(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
    +y: Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>) ->
    Iso.Rel<A,C,
      Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
      Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
      Key.composition(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)),
      Arrow.wrap_span(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r)),
      wrap_pb_rel_code(A,B,C,H,K,q,r),
      box_to_wrap_pb(A,B,C,H,K,q,r,y),y>:
  Iso.Rel{
    Iso.Witness{Pair.LinkPair{{==},{==}}},
    wrap_pb_pair_ends(A,B,C,H,K,q,r,box_to_wrap_pb(A,B,C,H,K,q,r,y),y,{==},{==})
  }

def wrap_pb_forth_vec(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
    +len: Nat,
    +xs: Finite.Vec(Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,len)) ->
    Finite.Vec(Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{wrap_pb_to_box(A,B,C,H,K,q,r,x),
            wrap_pb_forth_vec(A,B,C,H,K,q,r,p,xt)}

def wrap_pb_forth_rel(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
    +len: Nat,
    +xs: Finite.Vec(Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,len)) ->
    Batch.Related(A,C,
      Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
      Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
      Key.composition(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)),
      Arrow.wrap_span(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r)),
      wrap_pb_rel_code(A,B,C,H,K,q,r),
      len,xs,wrap_pb_forth_vec(A,B,C,H,K,q,r,len,xs)):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{
            Iso.Rel{Iso.Witness{Pair.LinkPair{{==},{==}}},wrap_pb_ends(A,B,C,H,K,q,r,x)},
            wrap_pb_forth_rel(A,B,C,H,K,q,r,p,xt)}

def wrap_pb_back_vec(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
    +len: Nat,
    +ys: Finite.Vec(Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,len)) ->
    Finite.Vec(Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          Finite.Cell{box_to_wrap_pb(A,B,C,H,K,q,r,y),
            wrap_pb_back_vec(A,B,C,H,K,q,r,p,yt)}

def wrap_pb_back_rels(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>,
    +len: Nat,
    +ys: Finite.Vec(Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,len)) ->
    Batch.Related(A,C,
      Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
      Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
      Key.composition(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)),
      Arrow.wrap_span(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r)),
      wrap_pb_rel_code(A,B,C,H,K,q,r),
      len,wrap_pb_back_vec(A,B,C,H,K,q,r,len,ys),ys):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          Finite.Cell{wrap_pb_back_rel(A,B,C,H,K,q,r,y),
            wrap_pb_back_rels(A,B,C,H,K,q,r,p,yt)}

def wrap_pb_out_parts(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
    +x1: Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
    +x2: Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
    +y1: Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
    +y2: Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
    rel1: Pair.LinkPair<
      {Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)) ==
       Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)) : H},
      {Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)) ==
       Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)) : K}>,
    rel2: Pair.LinkPair<
      {Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)) ==
       Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)) : H},
      {Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)) ==
       Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)) : K}>,
    parts: (Key.Same(Vertex.Box<H>,Vertex.Box<I>,Arrow.wrap_key(H,I,fi),
              Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1),
              Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)) &
            Key.Same(Vertex.Box<K>,Vertex.Box<J>,Arrow.wrap_key(K,J,gi),
              Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1),
              Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)))) ->
    Key.Same(
      Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
      Vertex.Box<Pair.LinkPair<I,J>>,
      Arrow.wrap_key(Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,
        Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi)),
      y1,y2):
  match rel1 rel2:
    case Pair.LinkPair{ef1,es1} Pair.LinkPair{ef2,es2}:
      (ls,rs) = parts
      Arrow.same_backward(Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,
        Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),y1,y2,
        Key.keys_backward(A,B,C,H,K,I,J,q,r,fi,gi,
          Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1),
          Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2),
          Structural.key_same_cast(H,I,fi,
            Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
              Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)),
            Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
              Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)),
            Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)),
            Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)),
            ef1,ef2,
            Arrow.same_forward(H,I,fi,
              Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1),
              Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2),ls)),
          Structural.key_same_cast(K,J,gi,
            Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
              Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)),
            Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
              Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)),
            Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)),
            Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)),
            es1,es2,
            Arrow.same_forward(K,J,gi,
              Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1),
              Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2),rs))))

def wrap_pb_out_at(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
    +x1: Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
    +x2: Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
    +y1: Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
    +y2: Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
    same: Key.Same(
      Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
      Pair.LinkPair<Vertex.Box<I>,Vertex.Box<J>>,
      Key.pullback_key(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),
        Arrow.wrap_key(H,I,fi),Arrow.wrap_key(K,J,gi)),
      x1,x2),
    rel1: Pair.LinkPair<
      {Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)) ==
       Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)) : H},
      {Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)) ==
       Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)) : K}>,
    rel2: Pair.LinkPair<
      {Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)) ==
       Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)) : H},
      {Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)) ==
       Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)) : K}>) ->
    Key.Same(
      Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
      Vertex.Box<Pair.LinkPair<I,J>>,
      Arrow.wrap_key(Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,
        Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi)),
      y1,y2):
  wrap_pb_out_parts(A,B,C,H,K,I,J,q,r,fi,gi,x1,x2,y1,y2,rel1,rel2,
    Key.keys_forward(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),
      Arrow.wrap_key(H,I,fi),Arrow.wrap_key(K,J,gi),x1,x2,same))

def wrap_pb_into_parts(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
    +x1: Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
    +x2: Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
    +y1: Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
    +y2: Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
    rel1: Pair.LinkPair<
      {Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)) ==
       Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)) : H},
      {Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)) ==
       Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)) : K}>,
    rel2: Pair.LinkPair<
      {Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)) ==
       Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)) : H},
      {Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)) ==
       Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)) : K}>,
    parts: (Key.Same(H,I,fi,
              Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)),
              Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2))) &
            Key.Same(K,J,gi,
              Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)),
              Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2))))) ->
    Key.Same(
      Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
      Pair.LinkPair<Vertex.Box<I>,Vertex.Box<J>>,
      Key.pullback_key(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),
        Arrow.wrap_key(H,I,fi),Arrow.wrap_key(K,J,gi)),
      x1,x2):
  match rel1 rel2:
    case Pair.LinkPair{ef1,es1} Pair.LinkPair{ef2,es2}:
      (ls,rs) = parts
      Key.keys_backward(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),
        Arrow.wrap_key(H,I,fi),Arrow.wrap_key(K,J,gi),
        x1,x2,
        Arrow.same_backward(H,I,fi,
          Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
            Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1),
          Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
            Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2),
          Structural.key_same_cast(H,I,fi,
            Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)),
            Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)),
            Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
              Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)),
            Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
              Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)),
            Equal.sym(H,
              Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)),
              Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)),ef1),
            Equal.sym(H,
              Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)),
              Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)),ef2),
            ls)),
        Arrow.same_backward(K,J,gi,
          Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
            Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1),
          Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
            Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2),
          Structural.key_same_cast(K,J,gi,
            Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)),
            Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)),
            Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
              Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)),
            Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
              Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)),
            Equal.sym(K,
              Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)),
              Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)),es1),
            Equal.sym(K,
              Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)),
              Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)),es2),
            rs)))

def wrap_pb_into_at(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
    +x1: Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
    +x2: Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
    +y1: Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
    +y2: Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
    same: Key.Same(
      Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
      Vertex.Box<Pair.LinkPair<I,J>>,
      Arrow.wrap_key(Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,
        Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi)),
      y1,y2),
    rel1: Pair.LinkPair<
      {Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)) ==
       Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)) : H},
      {Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)) ==
       Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)) : K}>,
    rel2: Pair.LinkPair<
      {Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)) ==
       Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)) : H},
      {Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)) ==
       Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)) : K}>) ->
    Key.Same(
      Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
      Pair.LinkPair<Vertex.Box<I>,Vertex.Box<J>>,
      Key.pullback_key(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),
        Arrow.wrap_key(H,I,fi),Arrow.wrap_key(K,J,gi)),
      x1,x2):
  wrap_pb_into_parts(A,B,C,H,K,I,J,q,r,fi,gi,x1,x2,y1,y2,rel1,rel2,
    Key.keys_forward(A,B,C,H,K,I,J,q,r,fi,gi,
      Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1),
      Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2),
      Arrow.same_forward(Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,
        Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),y1,y2,same)))

def wrap_pullback_batched_iso(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>) ->
    BatchedIso.Iso<A,C,
      Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
      Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
      Pair.LinkPair<Vertex.Box<I>,Vertex.Box<J>>,
      Vertex.Box<Pair.LinkPair<I,J>>,
      Key.composition(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)),
      Arrow.wrap_span(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r)),
      Key.pullback_key(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
        Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),
        Arrow.wrap_key(H,I,fi),Arrow.wrap_key(K,J,gi)),
      Arrow.wrap_key(Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,
        Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi))>:
  +rcode: Iso.Code<Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
    Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>> = wrap_pb_rel_code(A,B,C,H,K,q,r)
  BatchedIso.Iso{
    rcode,
    len => xs =>
      (wrap_pb_forth_vec(A,B,C,H,K,q,r,len,xs),
       wrap_pb_forth_rel(A,B,C,H,K,q,r,len,xs)),
    len => ys =>
      (wrap_pb_back_vec(A,B,C,H,K,q,r,len,ys),
       wrap_pb_back_rels(A,B,C,H,K,q,r,len,ys)),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      Structural.with_iso_rel(A,C,
        Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
          Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
        Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
        Key.composition(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
          Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)),
        Arrow.wrap_span(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r)),
        rcode,x1,y1,
        Key.Same(
          Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
          Vertex.Box<Pair.LinkPair<I,J>>,
          Arrow.wrap_key(Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,
            Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi)),
          y1,y2),
        r1,c1 => e1 =>
      Structural.with_iso_rel(A,C,
        Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
          Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
        Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
        Key.composition(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
          Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)),
        Arrow.wrap_span(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r)),
        rcode,x2,y2,
        Key.Same(
          Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
          Vertex.Box<Pair.LinkPair<I,J>>,
          Arrow.wrap_key(Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,
            Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi)),
          y1,y2),
        r2,c2 => e2 =>
          wrap_pb_out_at(A,B,C,H,K,I,J,q,r,fi,gi,x1,x2,y1,y2,same,
            Structural.unwrap_iso_witness(
              Pair.LinkPair<
                {Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                  Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)) ==
                 Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)) : H},
                {Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                  Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)) ==
                 Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)) : K}>,c1),
            Structural.unwrap_iso_witness(
              Pair.LinkPair<
                {Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                  Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)) ==
                 Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)) : H},
                {Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                  Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)) ==
                 Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)) : K}>,c2)))),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      Structural.with_iso_rel(A,C,
        Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
          Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
        Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
        Key.composition(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
          Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)),
        Arrow.wrap_span(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r)),
        rcode,x1,y1,
        Key.Same(
          Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
            Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
          Pair.LinkPair<Vertex.Box<I>,Vertex.Box<J>>,
          Key.pullback_key(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
            Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),
            Arrow.wrap_key(H,I,fi),Arrow.wrap_key(K,J,gi)),
          x1,x2),
        r1,c1 => e1 =>
      Structural.with_iso_rel(A,C,
        Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
          Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
        Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
        Key.composition(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
          Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)),
        Arrow.wrap_span(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r)),
        rcode,x2,y2,
        Key.Same(
          Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
            Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
          Pair.LinkPair<Vertex.Box<I>,Vertex.Box<J>>,
          Key.pullback_key(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
            Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),
            Arrow.wrap_key(H,I,fi),Arrow.wrap_key(K,J,gi)),
          x1,x2),
        r2,c2 => e2 =>
          wrap_pb_into_at(A,B,C,H,K,I,J,q,r,fi,gi,x1,x2,y1,y2,same,
            Structural.unwrap_iso_witness(
              Pair.LinkPair<
                {Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                  Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)) ==
                 Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)) : H},
                {Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                  Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x1)) ==
                 Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y1)) : K}>,c1),
            Structural.unwrap_iso_witness(
              Pair.LinkPair<
                {Vertex.unbox(H,Key.first(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                  Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)) ==
                 Key.first(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)) : H},
                {Vertex.unbox(K,Key.second(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
                  Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),x2)) ==
                 Key.second(A,B,C,H,K,q,r,Vertex.unbox(Key.Pullback<A,B,C,H,K,q,r>,y2)) : K}>,c2))))
  }

def wrap_pullback_iso_fn(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>) ->
    Path.Commutation(A,B,C,
      Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
      Vertex.Box<I>,Vertex.Box<J>,Vertex.Box<Pair.LinkPair<I,J>>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),
      Arrow.wrap_span(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r)),
      Arrow.wrap_key(H,I,fi),Arrow.wrap_key(K,J,gi),
      Arrow.wrap_key(Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,
        Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi))):
  BatchedIso.to_paired(A,C,
    Key.Pullback<A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)>,
    Vertex.Box<Key.Pullback<A,B,C,H,K,q,r>>,
    Pair.LinkPair<Vertex.Box<I>,Vertex.Box<J>>,
    Vertex.Box<Pair.LinkPair<I,J>>,
    Key.composition(A,B,C,Vertex.Box<H>,Vertex.Box<K>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r)),
    Arrow.wrap_span(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r)),
    Key.pullback_key(A,B,C,Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
      Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(B,C,K,r),
      Arrow.wrap_key(H,I,fi),Arrow.wrap_key(K,J,gi)),
    Arrow.wrap_key(Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,
      Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi)),
    wrap_pullback_batched_iso(A,B,C,H,K,I,J,q,r,fi,gi))

def target_commutes(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n)) -> Dispatch.commutation(U,triangle_packet(n,U,m,s,d)):
  +va: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  +vb: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +vc: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
  +r1: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
  +r2: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,d)
  wrap_pullback_iso_fn(
    Vertex.Carrier(U,va),Vertex.Carrier(U,vb),Vertex.Carrier(U,vc),
    RestrictedLink<U,va,vb,r1>,RestrictedLink<U,vb,vc,r2>,
    Pair.LinkPair<Vertex.Carrier(U,va),Vertex.Carrier(U,vb)>,
    Pair.LinkPair<Vertex.Carrier(U,vb),Vertex.Carrier(U,vc)>,
    rel_span(U,va,vb,r1),rel_span(U,vb,vc,r2),
    rel_key(U,va,vb,r1),rel_key(U,vb,vc,r2))

# Inheritance <-> literal identity Inclusion correspondence.
def inclusion_of_subset_step(-U: Data, +src: Vertex.Code<U>, +dst: Vertex.Code<U>,
    inj_dst: Ambient.Injective(Vertex.Carrier(U,dst),U,Vertex.embedding(U,dst)),
    +a: Vertex.Carrier(U,src), +u: U,
    +oa: Ambient.Equal(Vertex.Carrier(U,src),U,U,Vertex.embedding(U,src),Fn.identity(U),a,u),
    mb: Structural.Member<U,dst,u>) ->
    LawInclusion.At<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
      Vertex.Box<InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>>,
      Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>>,
      Arrow.wrap_span(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
        InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>,
        InclNorm.span(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst))),
      Arrow.wrap_key(
        InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>,
        Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
        InclNorm.key(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst))),
      Vertex.embedding(U,src),Vertex.embedding(U,dst),a>:
  match mb:
    case Structural.Member{b,ob}:
      +lit: Ambient.Equal(Vertex.Carrier(U,dst),Vertex.Carrier(U,src),U,
          Vertex.embedding(U,dst),Vertex.embedding(U,src),b,a) =
        Vertex.code_trans(Vertex.Carrier(U,dst),U,Vertex.Carrier(U,src),U,
          Vertex.embedding(U,dst),Fn.identity(U),Vertex.embedding(U,src),b,u,a,
          ob,Vertex.code_sym(Vertex.Carrier(U,src),U,U,Vertex.embedding(U,src),Fn.identity(U),a,u,oa))
      LawInclusion.At{
        Vertex.Box{InclNorm.Link{a,b,lit}},
        b,{==},{==},lit,
        bx => by => sx => sy =>
          Arrow.same_backward(
            InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>,
            Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
            InclNorm.key(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)),
            bx,by,
            InclNorm.unique(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
              Vertex.embedding(U,src),Vertex.embedding(U,dst),inj_dst,a,
              Vertex.unbox(InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>,bx),
              Vertex.unbox(InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>,by),
              sx,sy))
      }

def inclusion_of_subset_real_go(-U: Data, +src: Vertex.Code<U>, +dst: Vertex.Code<U>,
    inj_dst: Ambient.Injective(Vertex.Carrier(U,dst),U,Vertex.embedding(U,dst)),
    sub_fn: @+u: U -> Structural.Member<U,src,u> -> Structural.Member<U,dst,u>,
    +a: Vertex.Carrier(U,src), +u: U,
    oa: Ambient.Equal(Vertex.Carrier(U,src),U,U,Vertex.embedding(U,src),Fn.identity(U),a,u)) ->
    LawInclusion.At<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
      Vertex.Box<InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>>,
      Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>>,
      Arrow.wrap_span(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
        InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>,
        InclNorm.span(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst))),
      Arrow.wrap_key(
        InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>,
        Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
        InclNorm.key(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst))),
      Vertex.embedding(U,src),Vertex.embedding(U,dst),a>:
  +oa: Ambient.Equal(Vertex.Carrier(U,src),U,U,Vertex.embedding(U,src),Fn.identity(U),a,u) = oa
  inclusion_of_subset_step(U,src,dst,inj_dst,a,u,oa,sub_fn(u,Structural.Member{a,oa}))

def inclusion_of_subset_real(-U: Data, +src: Vertex.Code<U>, +dst: Vertex.Code<U>,
    inj_dst: Ambient.Injective(Vertex.Carrier(U,dst),U,Vertex.embedding(U,dst)),
    sub_fn: @+u: U -> Structural.Member<U,src,u> -> Structural.Member<U,dst,u>,
    +a: Vertex.Carrier(U,src),
    real: &u: U -> Ambient.Equal(Vertex.Carrier(U,src),U,U,Vertex.embedding(U,src),Fn.identity(U),a,u)) ->
    LawInclusion.At<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
      Vertex.Box<InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>>,
      Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>>,
      Arrow.wrap_span(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
        InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>,
        InclNorm.span(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst))),
      Arrow.wrap_key(
        InclNorm.Link<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst)>,
        Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
        InclNorm.key(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),Vertex.embedding(U,src),Vertex.embedding(U,dst))),
      Vertex.embedding(U,src),Vertex.embedding(U,dst),a>:
  match real:
    case (u,oa): inclusion_of_subset_real_go(U,src,dst,inj_dst,sub_fn,a,u,oa)

def inclusion_of_inherits(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +e: Index.At(n),
    +he: {Core.row_super(n,m,d) == Some{e} : Maybe<&2,Index.At(n)>},
    inh: Structural.Inherits(n,U,m,s),
    adm_src: Structural.Admitted(n,U,s),
    adm_dst: Structural.Admitted(n,U,s)) ->
    Dispatch.inclusion(U,Packet.Unary{
      Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,e),
      inclusion_edge(U,Structural.head_at(n,U,s,d),Structural.head_at(n,U,s,e))}):
  +vsrc: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +vdst: Vertex.Code<U> = Structural.head_at(n,U,s,e)
  a =>
    inclusion_of_subset_real(U,vsrc,vdst,
      vertex_inj(U,vdst,adm_dst(e)),
      u => hd => inh(d,e,he,u,hd),
      a,
      Structural.realize_to_ambient(Vertex.Carrier(U,vsrc),U,Vertex.embedding(U,vsrc),a,
        vertex_live(U,vsrc,adm_src(d))(a)))

def inclusion_to_subset_at(-U: Data, +src: Vertex.Code<U>, +dst: Vertex.Code<U>,
    -H: Data, -I: Data,
    +q: Raw.Code<Vertex.Carrier(U,src),Vertex.Carrier(U,dst),H>,
    +key: Fn.Code<H,I>,
    -u: U, -a: Vertex.Carrier(U,src),
    oa: Ambient.Equal(Vertex.Carrier(U,src),U,U,Vertex.embedding(U,src),Fn.identity(U),a,u),
    at: LawInclusion.At<U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),H,I,q,key,
      Vertex.embedding(U,src),Vertex.embedding(U,dst),a>) ->
    Structural.Member<U,dst,u>:
  match at:
    case LawInclusion.At{link,b,src_eq,tgt_eq,lit,uniq}:
      Structural.Member{
        b,
        Vertex.code_trans(Vertex.Carrier(U,dst),Vertex.Carrier(U,src),U,U,
          Vertex.embedding(U,dst),Vertex.embedding(U,src),Fn.identity(U),b,a,u,lit,oa)
      }

def inclusion_arrow_to_subset(-U: Data, +src: Vertex.Code<U>, +dst: Vertex.Code<U>,
    -H: Data, -I: Data,
    +q: Raw.Code<Vertex.Carrier(U,src),Vertex.Carrier(U,dst),H>,
    +key: Fn.Code<H,I>,
    incl: LawInclusion.Inclusion(U,Vertex.Carrier(U,src),Vertex.Carrier(U,dst),H,I,q,key,
      Vertex.embedding(U,src),Vertex.embedding(U,dst)),
    -u: U, mem: Structural.Member<U,src,u>) ->
    Structural.Member<U,dst,u>:
  match mem:
    case Structural.Member{a,oa}:
      inclusion_to_subset_at(U,src,dst,H,I,q,key,u,a,oa,incl(a))

def inclusion_to_inherits(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +e: Index.At(n),
    incl: Dispatch.inclusion(U,Packet.Unary{
      Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,e),
      inclusion_edge(U,Structural.head_at(n,U,s,d),Structural.head_at(n,U,s,e))}),
    +u: U, hd: Structural.InHead(n,U,s,d,u)) ->
    Structural.InHead(n,U,s,e,u):
  +vsrc: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +vdst: Vertex.Code<U> = Structural.head_at(n,U,s,e)
  inclusion_arrow_to_subset(U,vsrc,vdst,
    Vertex.Box<InclNorm.Link<U,Vertex.Carrier(U,vsrc),Vertex.Carrier(U,vdst),Vertex.embedding(U,vsrc),Vertex.embedding(U,vdst)>>,
    Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vsrc),Vertex.Carrier(U,vdst)>>,
    Arrow.wrap_span(Vertex.Carrier(U,vsrc),Vertex.Carrier(U,vdst),
      InclNorm.Link<U,Vertex.Carrier(U,vsrc),Vertex.Carrier(U,vdst),Vertex.embedding(U,vsrc),Vertex.embedding(U,vdst)>,
      InclNorm.span(U,Vertex.Carrier(U,vsrc),Vertex.Carrier(U,vdst),Vertex.embedding(U,vsrc),Vertex.embedding(U,vdst))),
    Arrow.wrap_key(
      InclNorm.Link<U,Vertex.Carrier(U,vsrc),Vertex.Carrier(U,vdst),Vertex.embedding(U,vsrc),Vertex.embedding(U,vdst)>,
      Pair.LinkPair<Vertex.Carrier(U,vsrc),Vertex.Carrier(U,vdst)>,
      InclNorm.key(U,Vertex.Carrier(U,vsrc),Vertex.Carrier(U,vdst),Vertex.embedding(U,vsrc),Vertex.embedding(U,vdst))),
    incl,u,hd)

# Exact-one multiplicity laws (Relational.lean: inRange_one_iff, one_iff_total_single,
# parent_one_iff, deref_one_iff).
def in_range_one_to(-H: Data, -I: Data, +key: Fn.Code<H,I>,
    bounds: Range.InRange(H,I,key,Defaults.one())) ->
    (H & One.Single(H,I,key)):
  One.characterize(H,I,key,bounds)

def in_range_one_of(-H: Data, -I: Data, +key: Fn.Code<H,I>,
    +h: H, single: One.Single(H,I,key)) ->
    Range.InRange(H,I,key,Defaults.one()):
  One.of_inhabited_single(H,I,key,h,single)

def one_total_single_to(-A: Data, -B: Data, -H: Data, -I: Data,
    +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>,
    source_live: Fn.Realizes(H,A,Raw.source(A,B,H,q)),
    one1: Multiplicity.TargetMultiplicity(A,B,H,I,q,key,Defaults.one()),
    one2: Multiplicity.TargetMultiplicity(A,B,H,I,q,key,Defaults.one())) ->
    (Unary.Total(A,B,H,q) & Unary.SingleValued(A,B,H,I,q,key)):
  (OneSpan.to_total(A,B,H,I,q,key,one1),
   OneSpan.to_single(A,B,H,I,q,key,source_live,one2))

def one_total_single_of(-A: Data, -B: Data, -H: Data, -I: Data,
    +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>,
    total: Unary.Total(A,B,H,q),
    single: Unary.SingleValued(A,B,H,I,q,key)) ->
    Multiplicity.TargetMultiplicity(A,B,H,I,q,key,Defaults.one()):
  OneSpan.of_total_single(A,B,H,I,q,key,total,single)

def cast_in_head(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    -d1: Index.At(n), -d2: Index.At(n), -u: U,
    eq: {d1 == d2 : Index.At(n)}, h: Structural.InHead(n,U,s,d1,u)) ->
    Structural.InHead(n,U,s,d2,u):
  %eq : Structural.InHead(n,U,s,_,u)
  h

def parent_typed_member_use(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), -pu: U, -xu: U,
    res: Structural.InHead(n,U,s,d,xu) &
      (&c: Index.At(n) -> ({Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & Structural.InHead(n,U,s,c,pu)))) ->
    Structural.InHead(n,U,s,parent_or_self(n,m,d),pu):
  match res:
    case (hx,(+c,(hc,hp_c))):
      cast_in_head(n,U,s,c,parent_or_self(n,m,d),pu,
        Equal.sym(Index.At(n),parent_or_self(n,m,d),c,parent_or_self_eq(n,m,d,c,hc)),
        hp_c)

def parent_typed_member(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    ctyped: Structural.ContainsTyped(n,U,m,s),
    +d: Index.At(n), +pu: U, +xu: U, hpx: Structural.InContains(n,U,s,d,pu,xu)) ->
    Structural.InHead(n,U,s,parent_or_self(n,m,d),pu):
  parent_typed_member_use(n,U,m,s,d,pu,xu,ctyped(d,pu,xu,hpx))

def deref_typed_member_use(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), -xu: U, -tu: U,
    res: Structural.InHead(n,U,s,d,xu) &
      (&c: Index.At(n) -> ({Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & Structural.InHead(n,U,s,c,tu)))) ->
    Structural.InHead(n,U,s,target_or_self(n,m,d),tu):
  match res:
    case (hx,(+c,(hc,ht_c))):
      cast_in_head(n,U,s,c,target_or_self(n,m,d),tu,
        Equal.sym(Index.At(n),target_or_self(n,m,d),c,target_or_self_eq(n,m,d,c,hc)),
        ht_c)

def deref_typed_member(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    dtyped: Structural.DerefTyped(n,U,m,s),
    +d: Index.At(n), +xu: U, +tu: U, hxt: Structural.InDeref(n,U,s,d,xu,tu)) ->
    Structural.InHead(n,U,s,target_or_self(n,m,d),tu):
  deref_typed_member_use(n,U,m,s,d,xu,tu,dtyped(d,xu,tu,hxt))

# Closed endpoint realizations and key-respect proofs on wrapped RestrictedLink spans.
def box_rlink_left(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    +bh: Vertex.Box<RestrictedLink<U,src,dst,rel>>) ->
    (&a: Vertex.Carrier(U,src) ->
      {a == rlink_left(U,src,dst,rel,Vertex.unbox(RestrictedLink<U,src,dst,rel>,bh)) :
        Vertex.Carrier(U,src)}):
  match bh:
    case Vertex.Box{RestrictedLink{a,b,au,bu,oa,ob,ir}}:
      (a,{==})

def box_rlink_right(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    +bh: Vertex.Box<RestrictedLink<U,src,dst,rel>>) ->
    (&b: Vertex.Carrier(U,dst) ->
      {b == rlink_right(U,src,dst,rel,Vertex.unbox(RestrictedLink<U,src,dst,rel>,bh)) :
        Vertex.Carrier(U,dst)}):
  match bh:
    case Vertex.Box{RestrictedLink{a,b,au,bu,oa,ob,ir}}:
      (b,{==})

def rel_wrap_respect(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>) ->
    Key.Respect(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
      Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>>,
      Arrow.wrap_span(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
        RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel)),
      Arrow.wrap_key(RestrictedLink<U,src,dst,rel>,
        Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
        rel_key(U,src,dst,rel))):
  bx => by => same =>
    Arrow.wrap_respect(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
      RestrictedLink<U,src,dst,rel>,
      Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
      rel_span(U,src,dst,rel),rel_key(U,src,dst,rel),
      x => y => s => rel_respect_at(U,src,dst,rel,x,y,s),
      bx,by,same)

def inv_rel_wrap_respect(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>) ->
    Key.Respect(Vertex.Carrier(U,dst),Vertex.Carrier(U,src),
      Vertex.Box<RestrictedLink<U,src,dst,rel>>,
      Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>>,
      Arrow.wrap_span(Vertex.Carrier(U,dst),Vertex.Carrier(U,src),
        RestrictedLink<U,src,dst,rel>,
        Raw.inverse(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
          RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel))),
      Arrow.wrap_key(RestrictedLink<U,src,dst,rel>,
        Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
        rel_key(U,src,dst,rel))):
  bx => by => same =>
    Arrow.wrap_respect(Vertex.Carrier(U,dst),Vertex.Carrier(U,src),
      RestrictedLink<U,src,dst,rel>,
      Pair.LinkPair<Vertex.Carrier(U,src),Vertex.Carrier(U,dst)>,
      Raw.inverse(Vertex.Carrier(U,src),Vertex.Carrier(U,dst),
        RestrictedLink<U,src,dst,rel>,rel_span(U,src,dst,rel)),
      rel_key(U,src,dst,rel),
      x => y => s => inv_rel_respect_at(U,src,dst,rel,x,y,s),
      bx,by,same)

# Parent exact-one <-> UniqueParent (Relational.lean: parent_one_iff).
def parent_one_to_pair(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +xu: U,
    +b: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +ob: CarrierOwned(U,Structural.head_at(n,U,s,d),b,xu),
    unique_red: @+pa: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))) ->
      @+pb: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))) ->
      Raw.Red(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          Raw.inverse(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))),
        b,pa) ->
      Raw.Red(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          Raw.inverse(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))),
        b,pb) ->
      {pa == pb : Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))},
    +pu1: U, +pu2: U,
    +hpx1: Structural.InContains(n,U,s,d,pu1,xu),
    +hpx2: Structural.InContains(n,U,s,d,pu2,xu),
    mp1: Structural.InHead(n,U,s,parent_or_self(n,m,d),pu1),
    mp2: Structural.InHead(n,U,s,parent_or_self(n,m,d),pu2)) ->
    {pu1 == pu2 : U}:
  match mp1 mp2:
    case Structural.Member{a1,oa1_amb} Structural.Member{a2,oa2_amb}:
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
      +oa1: CarrierOwned(U,vp,a1,pu1) = owned_from_ambient(U,vp,a1,pu1,oa1_amb)
      +oa2: CarrierOwned(U,vp,a2,pu2) = owned_from_ambient(U,vp,a2,pu2,oa2_amb)
      +ea: {a1 == a2 : Vertex.Carrier(U,vp)} =
        unique_red(a1,a2,
          (Vertex.Box{RestrictedLink{a1,b,pu1,xu,oa1,ob,hpx1}},({==},{==})),
          (Vertex.Box{RestrictedLink{a2,b,pu2,xu,oa2,ob,hpx2}},({==},{==})))
      owned_same_u(U,vp,a1,a2,pu1,pu2,ea,oa1,oa2)

def parent_one_to_wit(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    ctyped1: Structural.ContainsTyped(n,U,m,s),
    ctyped2: Structural.ContainsTyped(n,U,m,s),
    +d: Index.At(n), +xu: U,
    +b: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +ob: CarrierOwned(U,Structural.head_at(n,U,s,d),b,xu),
    -a_wit: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    wit: Raw.Red(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))),
      b,a_wit),
    unique_red: @+pa: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))) ->
      @+pb: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))) ->
      Raw.Red(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          Raw.inverse(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))),
        b,pa) ->
      Raw.Red(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          Raw.inverse(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))),
        b,pb) ->
      {pa == pb : Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))}) ->
    Structural.UniqueParent(n,U,s,d,xu):
  match wit:
    case (Vertex.Box{RestrictedLink{a0,b0,pu0,xu0,oa0,ob0,hpx0}},(hb0,ha0)):
      +ex_u: {xu0 == xu : U} =
        owned_same_u(U,Structural.head_at(n,U,s,d),b0,b,xu0,xu,hb0,ob0,ob)
      +hpx0_norm: Structural.InContains(n,U,s,d,pu0,xu) =
        cast_pair_member(U,Structural.contains_at(n,U,s,d),pu0,xu0,pu0,xu,{==},ex_u,hpx0)
      (pu0,(hpx0_norm,
        pu1 => pu2 => hpx1 => hpx2 =>
          +h1: Structural.InContains(n,U,s,d,pu1,xu) = hpx1
          +h2: Structural.InContains(n,U,s,d,pu2,xu) = hpx2
          parent_one_to_pair(n,U,m,s,d,xu,b,ob,unique_red,pu1,pu2,h1,h2,
            parent_typed_member(n,U,m,s,ctyped1,d,pu1,xu,h1),
            parent_typed_member(n,U,m,s,ctyped2,d,pu2,xu,h2))))

# [proof->req~clafer-structural-satisfaction~1]
def parent_one_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed1: Structural.Typed(n,U,m,s),
    typed2: Structural.Typed(n,U,m,s),
    +d: Index.At(n), -p: Index.At(n),
    -hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    one: Dispatch.target_multiplicity(U,Defaults.one(),parent_packet(n,U,m,s,d)),
    +xu: U, hx: Structural.InHead(n,U,s,d,xu)) ->
    Structural.UniqueParent(n,U,s,d,xu):
  match typed1:
    case (ctyped1,dtyped1):
      match typed2:
        case (ctyped2,dtyped2):
          match hx:
            case Structural.Member{b,ob_amb}:
              +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
              +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
              +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
              u = Unique.of_one(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
                Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
                Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
                Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
                  RestrictedLink<U,vp,vd,rc>,
                  Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
                    RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc))),
                Arrow.wrap_key(RestrictedLink<U,vp,vd,rc>,
                  Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
                  rel_key(U,vp,vd,rc)),
                box_rlink_left(U,vp,vd,rc),
                inv_rel_wrap_respect(U,vp,vd,rc),
                one)
              with_unique_at(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
                Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
                Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
                  RestrictedLink<U,vp,vd,rc>,
                  Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
                    RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc))),
                b,Structural.UniqueParent(n,U,s,d,xu),
                u(b),
                a_wit => wit => unique_red =>
                  parent_one_to_wit(n,U,m,s,ctyped1,ctyped2,d,xu,b,
                    owned_from_ambient(U,vd,b,xu,ob_amb),a_wit,wit,unique_red))

def parent_one_of_unique_red(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    inj_p: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))),
    +b: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +xu: U, +ob: CarrierOwned(U,Structural.head_at(n,U,s,d),b,xu),
    uniq_u: @+p1: U -> @+p2: U ->
      Structural.InContains(n,U,s,d,p1,xu) -> Structural.InContains(n,U,s,d,p2,xu) -> {p1 == p2 : U},
    +pa1: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +pa2: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    red1: Raw.Red(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))),
      b,pa1),
    red2: Raw.Red(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))),
      b,pa2)) ->
    {pa1 == pa2 : Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))}:
  match red1:
    case (Vertex.Box{RestrictedLink{a1,b1,pu1,xu1,oa1,ob1,hpx1}},(hb1,ha1)):
      match red2:
        case (Vertex.Box{RestrictedLink{a2,b2,pu2,xu2,oa2,ob2,hpx2}},(hb2,ha2)):
          +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
          +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
          +ex1: {xu1 == xu : U} = owned_same_u(U,vd,b1,b,xu1,xu,hb1,ob1,ob)
          +ex2: {xu2 == xu : U} = owned_same_u(U,vd,b2,b,xu2,xu,hb2,ob2,ob)
          +ep12: {pu1 == pu2 : U} =
            uniq_u(pu1,pu2,
              cast_pair_member(U,Structural.contains_at(n,U,s,d),pu1,xu1,pu1,xu,{==},ex1,hpx1),
              cast_pair_member(U,Structural.contains_at(n,U,s,d),pu2,xu2,pu2,xu,{==},ex2,hpx2))
          +ea12: {a1 == a2 : Vertex.Carrier(U,vp)} =
            owned_same_carrier(U,vp,inj_p,a1,a2,pu1,pu2,ep12,oa1,oa2)
          Equal.trans(Vertex.Carrier(U,vp),pa1,a1,pa2,
            Equal.sym(Vertex.Carrier(U,vp),a1,pa1,ha1),
            Equal.trans(Vertex.Carrier(U,vp),a1,a2,pa2,ea12,ha2))

def parent_one_of_mp0(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    inj_p: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))),
    +b: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +xu: U, +ob: CarrierOwned(U,Structural.head_at(n,U,s,d),b,xu),
    +pu0: U, +hpx0: Structural.InContains(n,U,s,d,pu0,xu),
    uniq_u: @+p1: U -> @+p2: U ->
      Structural.InContains(n,U,s,d,p1,xu) -> Structural.InContains(n,U,s,d,p2,xu) -> {p1 == p2 : U},
    mp0: Structural.InHead(n,U,s,parent_or_self(n,m,d),pu0)) ->
    Unique.At<
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))),
      b>:
  match mp0:
    case Structural.Member{a0,oa0_amb}:
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
      +oa0: CarrierOwned(U,vp,a0,pu0) = owned_from_ambient(U,vp,a0,pu0,oa0_amb)
      Unique.At{
        a0,
        (Vertex.Box{RestrictedLink{a0,b,pu0,xu,oa0,ob,hpx0}},({==},{==})),
        pa1 => pa2 => r1 => r2 =>
          parent_one_of_unique_red(n,U,m,s,d,inj_p,b,xu,ob,uniq_u,pa1,pa2,r1,r2)
      }

def parent_one_of_up_step(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    ctyped: Structural.ContainsTyped(n,U,m,s),
    +d: Index.At(n),
    inj_p: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))),
    +b: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +xu: U, +ob: CarrierOwned(U,Structural.head_at(n,U,s,d),b,xu),
    +pu0: U, +hpx0: Structural.InContains(n,U,s,d,pu0,xu),
    uniq_u: @+p1: U -> @+p2: U ->
      Structural.InContains(n,U,s,d,p1,xu) -> Structural.InContains(n,U,s,d,p2,xu) -> {p1 == p2 : U}) ->
    Unique.At<
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))),
      b>:
  parent_one_of_mp0(n,U,m,s,d,inj_p,b,xu,ob,pu0,hpx0,uniq_u,
    parent_typed_member(n,U,m,s,ctyped,d,pu0,xu,hpx0))

def parent_one_of_up(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    ctyped: Structural.ContainsTyped(n,U,m,s),
    +d: Index.At(n),
    inj_p: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))),
    +b: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +xu: U, +ob: CarrierOwned(U,Structural.head_at(n,U,s,d),b,xu),
    up: Structural.UniqueParent(n,U,s,d,xu)) ->
    Unique.At<
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))),
      b>:
  match up:
    case (pu0,(hpx0,uniq_u)):
      parent_one_of_up_step(n,U,m,s,ctyped,d,inj_p,b,xu,ob,pu0,hpx0,uniq_u)

def parent_one_of_real_go(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    ctyped: Structural.ContainsTyped(n,U,m,s),
    +d: Index.At(n), +p: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    parents: Structural.Parents(n,U,m,s),
    inj_p: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))),
    +b: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +xu: U, ob_amb: Ambient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),b,xu)) ->
    Unique.At<
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))),
      b>:
  +ob_amb: Ambient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
    Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),b,xu) = ob_amb
  parent_one_of_up(n,U,m,s,ctyped,d,inj_p,b,xu,
    owned_from_ambient(U,Structural.head_at(n,U,s,d),b,xu,ob_amb),
    parents(d,p,hp,xu,Structural.Member{b,ob_amb}))

def parent_one_of_real(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    ctyped: Structural.ContainsTyped(n,U,m,s),
    +d: Index.At(n), +p: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    parents: Structural.Parents(n,U,m,s),
    inj_p: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))),
    +b: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    real: &xu: U -> Ambient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),b,xu)) ->
    Unique.At<
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))),
      b>:
  match real:
    case (xu,ob_amb):
      parent_one_of_real_go(n,U,m,s,ctyped,d,p,hp,parents,inj_p,b,xu,ob_amb)

# [proof->req~clafer-structural-satisfaction~1]
def parent_one_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed: Structural.Typed(n,U,m,s),
    adm1: Structural.Admitted(n,U,s),
    adm2: Structural.Admitted(n,U,s),
    +d: Index.At(n), +p: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    parents: Structural.Parents(n,U,m,s)) ->
    Dispatch.target_multiplicity(U,Defaults.one(),parent_packet(n,U,m,s,d)):
  match typed:
    case (ctyped,dtyped):
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
      Unique.to_one(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
        Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
        Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
        Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
          RestrictedLink<U,vp,vd,rc>,
          Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc))),
        Arrow.wrap_key(RestrictedLink<U,vp,vd,rc>,
          Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
          rel_key(U,vp,vd,rc)),
        box_rlink_left(U,vp,vd,rc),
        box_rlink_left(U,vp,vd,rc),
        parent_set_valued(n,U,m,s,d),
        b =>
          parent_one_of_real(n,U,m,s,ctyped,d,p,hp,parents,
            vertex_inj(U,vp,adm2(parent_or_self(n,m,d))),b,
            Structural.realize_to_ambient(Vertex.Carrier(U,vd),U,Vertex.embedding(U,vd),b,
              vertex_live(U,vd,adm1(d))(b))))

# Deref exact-one <-> UniqueDeref (Relational.lean: deref_one_iff).
def deref_one_to_pair(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +xu: U,
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,d),a,xu),
    unique_red: @+ta: Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))) ->
      @+tb: Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))) ->
      Raw.Red(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
        a,ta) ->
      Raw.Red(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
        a,tb) ->
      {ta == tb : Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))},
    +tu1: U, +tu2: U,
    +hxt1: Structural.InDeref(n,U,s,d,xu,tu1),
    +hxt2: Structural.InDeref(n,U,s,d,xu,tu2),
    mt1: Structural.InHead(n,U,s,target_or_self(n,m,d),tu1),
    mt2: Structural.InHead(n,U,s,target_or_self(n,m,d),tu2)) ->
    {tu1 == tu2 : U}:
  match mt1 mt2:
    case Structural.Member{t1,ot1_amb} Structural.Member{t2,ot2_amb}:
      +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
      +ot1: CarrierOwned(U,vt,t1,tu1) = owned_from_ambient(U,vt,t1,tu1,ot1_amb)
      +ot2: CarrierOwned(U,vt,t2,tu2) = owned_from_ambient(U,vt,t2,tu2,ot2_amb)
      +et: {t1 == t2 : Vertex.Carrier(U,vt)} =
        unique_red(t1,t2,
          (Vertex.Box{RestrictedLink{a,t1,xu,tu1,oa,ot1,hxt1}},({==},{==})),
          (Vertex.Box{RestrictedLink{a,t2,xu,tu2,oa,ot2,hxt2}},({==},{==})))
      owned_same_u(U,vt,t1,t2,tu1,tu2,et,ot1,ot2)

def deref_one_to_wit(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    dtyped1: Structural.DerefTyped(n,U,m,s),
    dtyped2: Structural.DerefTyped(n,U,m,s),
    +d: Index.At(n), +xu: U,
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,d),a,xu),
    -t_wit: Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
    wit: Raw.Red(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      a,t_wit),
    unique_red: @+ta: Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))) ->
      @+tb: Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))) ->
      Raw.Red(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
        a,ta) ->
      Raw.Red(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
        a,tb) ->
      {ta == tb : Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))}) ->
    Structural.UniqueDeref(n,U,s,d,xu):
  match wit:
    case (Vertex.Box{RestrictedLink{a0,t0,xu0,tu0,oa0,ot0,hxt0}},(ha0,ht0)):
      +ex_u: {xu0 == xu : U} =
        owned_same_u(U,Structural.head_at(n,U,s,d),a0,a,xu0,xu,ha0,oa0,oa)
      +hxt0_norm: Structural.InDeref(n,U,s,d,xu,tu0) =
        cast_pair_member(U,Structural.deref_at(n,U,s,d),xu0,tu0,xu,tu0,ex_u,{==},hxt0)
      (tu0,(hxt0_norm,
        tu1 => tu2 => hxt1 => hxt2 =>
          +h1: Structural.InDeref(n,U,s,d,xu,tu1) = hxt1
          +h2: Structural.InDeref(n,U,s,d,xu,tu2) = hxt2
          deref_one_to_pair(n,U,m,s,d,xu,a,oa,unique_red,tu1,tu2,h1,h2,
            deref_typed_member(n,U,m,s,dtyped1,d,xu,tu1,h1),
            deref_typed_member(n,U,m,s,dtyped2,d,xu,tu2,h2))))

# [proof->req~clafer-structural-satisfaction~1]
def deref_one_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed1: Structural.Typed(n,U,m,s),
    typed2: Structural.Typed(n,U,m,s),
    +d: Index.At(n), -t: Index.At(n),
    -ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    one: Dispatch.target_multiplicity(U,Defaults.one(),deref_packet(n,U,m,s,d)),
    +xu: U, hx: Structural.InHead(n,U,s,d,xu)) ->
    Structural.UniqueDeref(n,U,s,d,xu):
  match typed1:
    case (ctyped1,dtyped1):
      match typed2:
        case (ctyped2,dtyped2):
          match hx:
            case Structural.Member{a,oa_amb}:
              +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
              +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
              +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,d)
              u = Unique.of_one(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
                Vertex.Box<RestrictedLink<U,vd,vt,rd>>,
                Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>,
                Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
                  RestrictedLink<U,vd,vt,rd>,rel_span(U,vd,vt,rd)),
                Arrow.wrap_key(RestrictedLink<U,vd,vt,rd>,
                  Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
                  rel_key(U,vd,vt,rd)),
                box_rlink_right(U,vd,vt,rd),
                rel_wrap_respect(U,vd,vt,rd),
                one)
              with_unique_at(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
                Vertex.Box<RestrictedLink<U,vd,vt,rd>>,
                Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
                  RestrictedLink<U,vd,vt,rd>,rel_span(U,vd,vt,rd)),
                a,Structural.UniqueDeref(n,U,s,d,xu),
                u(a),
                t_wit => wit => unique_red =>
                  deref_one_to_wit(n,U,m,s,dtyped1,dtyped2,d,xu,a,
                    owned_from_ambient(U,vd,a,xu,oa_amb),t_wit,wit,unique_red))

def deref_one_of_unique_red(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    inj_t: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))),
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +xu: U, +oa: CarrierOwned(U,Structural.head_at(n,U,s,d),a,xu),
    uniq_u: @+t1: U -> @+t2: U ->
      Structural.InDeref(n,U,s,d,xu,t1) -> Structural.InDeref(n,U,s,d,xu,t2) -> {t1 == t2 : U},
    +ta1: Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
    +ta2: Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
    red1: Raw.Red(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      a,ta1),
    red2: Raw.Red(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      a,ta2)) ->
    {ta1 == ta2 : Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))}:
  match red1:
    case (Vertex.Box{RestrictedLink{a1,t1,xu1,tu1,oa1,ot1,hxt1}},(ha1,ht1)):
      match red2:
        case (Vertex.Box{RestrictedLink{a2,t2,xu2,tu2,oa2,ot2,hxt2}},(ha2,ht2)):
          +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
          +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
          +ex1: {xu1 == xu : U} = owned_same_u(U,vd,a1,a,xu1,xu,ha1,oa1,oa)
          +ex2: {xu2 == xu : U} = owned_same_u(U,vd,a2,a,xu2,xu,ha2,oa2,oa)
          +et12: {tu1 == tu2 : U} =
            uniq_u(tu1,tu2,
              cast_pair_member(U,Structural.deref_at(n,U,s,d),xu1,tu1,xu,tu1,ex1,{==},hxt1),
              cast_pair_member(U,Structural.deref_at(n,U,s,d),xu2,tu2,xu,tu2,ex2,{==},hxt2))
          +ec12: {t1 == t2 : Vertex.Carrier(U,vt)} =
            owned_same_carrier(U,vt,inj_t,t1,t2,tu1,tu2,et12,ot1,ot2)
          Equal.trans(Vertex.Carrier(U,vt),ta1,t1,ta2,
            Equal.sym(Vertex.Carrier(U,vt),t1,ta1,ht1),
            Equal.trans(Vertex.Carrier(U,vt),t1,t2,ta2,ec12,ht2))

def deref_one_of_mt0(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    inj_t: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))),
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +xu: U, +oa: CarrierOwned(U,Structural.head_at(n,U,s,d),a,xu),
    +tu0: U, +hxt0: Structural.InDeref(n,U,s,d,xu,tu0),
    uniq_u: @+t1: U -> @+t2: U ->
      Structural.InDeref(n,U,s,d,xu,t1) -> Structural.InDeref(n,U,s,d,xu,t2) -> {t1 == t2 : U},
    mt0: Structural.InHead(n,U,s,target_or_self(n,m,d),tu0)) ->
    Unique.At<
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      a>:
  match mt0:
    case Structural.Member{t0,ot0_amb}:
      +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
      +ot0: CarrierOwned(U,vt,t0,tu0) = owned_from_ambient(U,vt,t0,tu0,ot0_amb)
      Unique.At{
        t0,
        (Vertex.Box{RestrictedLink{a,t0,xu,tu0,oa,ot0,hxt0}},({==},{==})),
        ta1 => ta2 => r1 => r2 =>
          deref_one_of_unique_red(n,U,m,s,d,inj_t,a,xu,oa,uniq_u,ta1,ta2,r1,r2)
      }

def deref_one_of_ud_step(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    dtyped: Structural.DerefTyped(n,U,m,s),
    +d: Index.At(n),
    inj_t: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))),
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +xu: U, +oa: CarrierOwned(U,Structural.head_at(n,U,s,d),a,xu),
    +tu0: U, +hxt0: Structural.InDeref(n,U,s,d,xu,tu0),
    uniq_u: @+t1: U -> @+t2: U ->
      Structural.InDeref(n,U,s,d,xu,t1) -> Structural.InDeref(n,U,s,d,xu,t2) -> {t1 == t2 : U}) ->
    Unique.At<
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      a>:
  deref_one_of_mt0(n,U,m,s,d,inj_t,a,xu,oa,tu0,hxt0,uniq_u,
    deref_typed_member(n,U,m,s,dtyped,d,xu,tu0,hxt0))

def deref_one_of_ud(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    dtyped: Structural.DerefTyped(n,U,m,s),
    +d: Index.At(n),
    inj_t: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))),
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +xu: U, +oa: CarrierOwned(U,Structural.head_at(n,U,s,d),a,xu),
    ud: Structural.UniqueDeref(n,U,s,d,xu)) ->
    Unique.At<
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      a>:
  match ud:
    case (tu0,(hxt0,uniq_u)):
      deref_one_of_ud_step(n,U,m,s,dtyped,d,inj_t,a,xu,oa,tu0,hxt0,uniq_u)

def deref_one_of_real_go(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    dtyped: Structural.DerefTyped(n,U,m,s),
    +d: Index.At(n), +t: Index.At(n),
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    refs: Structural.References(n,U,m,s),
    inj_t: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))),
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +xu: U, oa_amb: Ambient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),a,xu)) ->
    Unique.At<
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      a>:
  +oa_amb: Ambient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
    Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),a,xu) = oa_amb
  deref_one_of_ud(n,U,m,s,dtyped,d,inj_t,a,xu,
    owned_from_ambient(U,Structural.head_at(n,U,s,d),a,xu,oa_amb),
    refs(d,t,ht,xu,Structural.Member{a,oa_amb}))

def deref_one_of_real(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    dtyped: Structural.DerefTyped(n,U,m,s),
    +d: Index.At(n), +t: Index.At(n),
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    refs: Structural.References(n,U,m,s),
    inj_t: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))),
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    real: &xu: U -> Ambient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),a,xu)) ->
    Unique.At<
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      a>:
  match real:
    case (xu,oa_amb):
      deref_one_of_real_go(n,U,m,s,dtyped,d,t,ht,refs,inj_t,a,xu,oa_amb)

# [proof->req~clafer-structural-satisfaction~1]
def deref_one_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed: Structural.Typed(n,U,m,s),
    adm1: Structural.Admitted(n,U,s),
    adm2: Structural.Admitted(n,U,s),
    +d: Index.At(n), +t: Index.At(n),
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    refs: Structural.References(n,U,m,s)) ->
    Dispatch.target_multiplicity(U,Defaults.one(),deref_packet(n,U,m,s,d)):
  match typed:
    case (ctyped,dtyped):
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
      +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,d)
      Unique.to_one(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
        Vertex.Box<RestrictedLink<U,vd,vt,rd>>,
        Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>,
        Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          RestrictedLink<U,vd,vt,rd>,rel_span(U,vd,vt,rd)),
        Arrow.wrap_key(RestrictedLink<U,vd,vt,rd>,
          Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
          rel_key(U,vd,vt,rd)),
        box_rlink_right(U,vd,vt,rd),
        box_rlink_right(U,vd,vt,rd),
        deref_set_valued(n,U,m,s,d),
        a =>
          deref_one_of_real(n,U,m,s,dtyped,d,t,ht,refs,
            vertex_inj(U,vt,adm2(target_or_self(n,m,d))),a,
            Structural.realize_to_ambient(Vertex.Carrier(U,vd),U,Vertex.embedding(U,vd),a,
              vertex_live(U,vd,adm1(d))(a))))

# Head multiplicity <-> Multiplicities (Interpretation.lean: head_multiplicity_iff).
def ContainsHeadsVec(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>, +d: Index.At(n), -pu: U,
    len: Nat, ys: Finite.Vec(Structural.ContainsFiber<n,U,s,d,pu>,len)) -> Data:
  match len:
    case 0n: Unit
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          Finite.Cell<
            Structural.InHead(n,U,s,d,Structural.contains_fiber_obj(n,U,s,d,pu,y)),
            ContainsHeadsVec(n,U,s,d,pu,p,yt)>

def BatchContainsHeads(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> @+pu: U -> @+len: Nat ->
  @+ys: Finite.Vec(Structural.ContainsFiber<n,U,s,d,pu>,len) ->
  ContainsHeadsVec(n,U,s,d,pu,len,ys)

def head_fib_to_cfib_step(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), -pu: U,
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    +bh: Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
    hs: {rlink_left(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),
      Vertex.unbox(RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,bh)) == a :
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))}) ->
    Structural.ContainsFiber<n,U,s,d,pu>:
  match bh:
    case Vertex.Box{RestrictedLink{a1,b1,pu1,xu1,oa1,ob1,hpx1}}:
      +ep: {pu1 == pu : U} =
        owned_same_u(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a1,a,pu1,pu,hs,oa1,oa)
      Structural.ContainsFiber{
        xu1,
        cast_pair_member(U,Structural.contains_at(n,U,s,d),pu1,xu1,pu,xu1,ep,{==},hpx1)
      }

def head_fib_to_cfib(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), -pu: U,
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    x: SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>) ->
    Structural.ContainsFiber<n,U,s,d,pu>:
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
  +xf: SpanFamily.Fiber<
    Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
    Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
    Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),
    a> = x
  head_fib_to_cfib_step(n,U,m,s,d,pu,a,oa,
    SpanFamily.index(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,xf),
    fiber_member(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,xf))

def head_fib_to_cfib_vec(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +pu: U,
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    +len: Nat,
    +xs: Finite.Vec(SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>,len)) ->
    Finite.Vec(Structural.ContainsFiber<n,U,s,d,pu>,len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x),
            head_fib_to_cfib_vec(n,U,m,s,d,pu,a,oa,p,xt)}

def head_fib_to_cfib_vec_at(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +pu: U,
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    +len: Nat,
    +xs: Finite.Vec(SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>,len)) ->
    Structural.VecAtFn(
      SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>,
      Structural.ContainsFiber<n,U,s,d,pu>,
      head_fib_to_cfib(n,U,m,s,d,pu,a,oa),len,xs,
      head_fib_to_cfib_vec(n,U,m,s,d,pu,a,oa,len,xs)):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{{==},head_fib_to_cfib_vec_at(n,U,m,s,d,pu,a,oa,p,xt)}

def head_fib_out_step(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), -pu: U,
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    +bh1: Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
    +hs1: {rlink_left(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),
      Vertex.unbox(RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,bh1)) == a :
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))},
    +bh2: Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
    +hs2: {rlink_left(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),
      Vertex.unbox(RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,bh2)) == a :
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))},
    same: {Vertex.Box{rlink_pair(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),
            Vertex.unbox(RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,bh1))} ==
           Vertex.Box{rlink_pair(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),
            Vertex.unbox(RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,bh2))} :
           Vertex.Box<Pair.LinkPair<
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>}) ->
    {Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib_step(n,U,m,s,d,pu,a,oa,bh1,hs1)) ==
     Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib_step(n,U,m,s,d,pu,a,oa,bh2,hs2)) : U}:
  match bh1 bh2:
    case Vertex.Box{RestrictedLink{a1,b1,pu1,xu1,oa1,ob1,hpx1}} Vertex.Box{RestrictedLink{a2,b2,pu2,xu2,oa2,ob2,hpx2}}:
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +epair: {Pair.LinkPair{a1,b1} == Pair.LinkPair{a2,b2} :
        Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>} =
        Equal.cong(Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
          Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
          Vertex.unbox(Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>),
          Vertex.Box{Pair.LinkPair{a1,b1}},Vertex.Box{Pair.LinkPair{a2,b2}},same)
      +eb: {b1 == b2 : Vertex.Carrier(U,vd)} =
        Equal.cong(Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
          Vertex.Carrier(U,vd),
          Pair.right(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)),
          Pair.LinkPair{a1,b1},Pair.LinkPair{a2,b2},epair)
      owned_same_u(U,vd,b1,b2,xu1,xu2,eb,ob1,ob2)

def head_fib_out(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), -pu: U,
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    +x1: SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>,
    +x2: SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>,
    same: Key.Same(
      SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>,
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>,
      BagFiber.key(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_key(
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          Pair.LinkPair<
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
          rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a),
      x1,x2)) ->
    {Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x1)) ==
     Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x2)) : U}:
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
  head_fib_out_step(n,U,m,s,d,pu,a,oa,
    SpanFamily.index(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,x1),
    fiber_member(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,x1),
    SpanFamily.index(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,x2),
    fiber_member(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,x2),
    BagFiber.same_forward(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),
      Arrow.wrap_key(RestrictedLink<U,vp,vd,rc>,
        Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,rel_key(U,vp,vd,rc)),
      a,x1,x2,same))

def head_fib_into_step(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), -pu: U,
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    inj_d: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d))),
    +bh1: Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
    +hs1: {rlink_left(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),
      Vertex.unbox(RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,bh1)) == a :
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))},
    +bh2: Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
    +hs2: {rlink_left(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),
      Vertex.unbox(RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,bh2)) == a :
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))},
    eu: {Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib_step(n,U,m,s,d,pu,a,oa,bh1,hs1)) ==
         Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib_step(n,U,m,s,d,pu,a,oa,bh2,hs2)) : U}) ->
    {Vertex.Box{rlink_pair(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),
      Vertex.unbox(RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,bh1))} ==
     Vertex.Box{rlink_pair(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),
      Vertex.unbox(RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,bh2))} :
     Vertex.Box<Pair.LinkPair<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>}:
  match bh1 bh2:
    case Vertex.Box{RestrictedLink{a1,b1,pu1,xu1,oa1,ob1,hpx1}} Vertex.Box{RestrictedLink{a2,b2,pu2,xu2,oa2,ob2,hpx2}}:
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +ea: {a1 == a2 : Vertex.Carrier(U,vp)} =
        Equal.trans(Vertex.Carrier(U,vp),a1,a,a2,hs1,Equal.sym(Vertex.Carrier(U,vp),a2,a,hs2))
      +eb: {b1 == b2 : Vertex.Carrier(U,vd)} =
        owned_same_carrier(U,vd,inj_d,b1,b2,xu1,xu2,eu,ob1,ob2)
      Equal.cong(Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
        Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
        z => Vertex.Box{z},
        Pair.LinkPair{a1,b1},Pair.LinkPair{a2,b2},
        Pair.ext(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),a1,a2,b1,b2,ea,eb))

def head_fib_into(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), -pu: U,
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    inj_d: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d))),
    +x1: SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>,
    +x2: SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>,
    eu: {Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x1)) ==
         Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x2)) : U}) ->
    Key.Same(
      SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>,
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>,
      BagFiber.key(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_key(
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          Pair.LinkPair<
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
          rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a),
      x1,x2):
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
  BagFiber.same_backward(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
    Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
    Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
    Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),
    Arrow.wrap_key(RestrictedLink<U,vp,vd,rc>,
      Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,rel_key(U,vp,vd,rc)),
    a,x1,x2,
    head_fib_into_step(n,U,m,s,d,pu,a,oa,inj_d,
      SpanFamily.index(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
        Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,x1),
      fiber_member(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
        Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,x1),
      SpanFamily.index(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
        Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,x2),
      fiber_member(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
        Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,x2),
      eu))

def head_fib_forth_embedding(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +pu: U,
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    inj_d: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)))) ->
    Embedding.Embedding<
      SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>,
      Structural.ContainsFiber<n,U,s,d,pu>,
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>,
      U,
      BagFiber.key(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_key(
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          Pair.LinkPair<
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
          rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a),
      Structural.contains_fiber_key(n,U,s,d,pu)>:
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
  Structural.functional_embedding(
    SpanFamily.Fiber<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a>,
    Structural.ContainsFiber<n,U,s,d,pu>,
    Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
    U,
    BagFiber.key(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),
      Arrow.wrap_key(RestrictedLink<U,vp,vd,rc>,
        Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,rel_key(U,vp,vd,rc)),a),
    Structural.contains_fiber_key(n,U,s,d,pu),
    Fn.Code{head_fib_to_cfib(n,U,m,s,d,pu,a,oa)},
    len => xs =>
      (head_fib_to_cfib_vec(n,U,m,s,d,pu,a,oa,len,xs),
       head_fib_to_cfib_vec_at(n,U,m,s,d,pu,a,oa,len,xs)),
    x1 => x2 => y1 => y2 => ey1 => ey2 => same =>
      Equal.trans(U,
        Structural.contains_fiber_obj(n,U,s,d,pu,y1),
        Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x1)),
        Structural.contains_fiber_obj(n,U,s,d,pu,y2),
        Equal.cong(Structural.ContainsFiber<n,U,s,d,pu>,U,
          Structural.contains_fiber_obj(n,U,s,d,pu),
          y1,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x1),ey1),
        Equal.trans(U,
          Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x1)),
          Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x2)),
          Structural.contains_fiber_obj(n,U,s,d,pu,y2),
          head_fib_out(n,U,m,s,d,pu,a,oa,x1,x2,same),
          Equal.sym(U,
            Structural.contains_fiber_obj(n,U,s,d,pu,y2),
            Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x2)),
            Equal.cong(Structural.ContainsFiber<n,U,s,d,pu>,U,
              Structural.contains_fiber_obj(n,U,s,d,pu),
              y2,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x2),ey2)))),
    x1 => x2 => y1 => y2 => ey1 => ey2 => same =>
      head_fib_into(n,U,m,s,d,pu,a,oa,inj_d,x1,x2,
        Equal.trans(U,
          Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x1)),
          Structural.contains_fiber_obj(n,U,s,d,pu,y1),
          Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x2)),
          Equal.sym(U,
            Structural.contains_fiber_obj(n,U,s,d,pu,y1),
            Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x1)),
            Equal.cong(Structural.ContainsFiber<n,U,s,d,pu>,U,
              Structural.contains_fiber_obj(n,U,s,d,pu),
              y1,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x1),ey1)),
          Equal.trans(U,
            Structural.contains_fiber_obj(n,U,s,d,pu,y1),
            Structural.contains_fiber_obj(n,U,s,d,pu,y2),
            Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x2)),
            same,
            Equal.cong(Structural.ContainsFiber<n,U,s,d,pu>,U,
              Structural.contains_fiber_obj(n,U,s,d,pu),
              y2,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x2),ey2)))))

def cfib_back_rel_code(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), -pu: U,
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu)) ->
    Iso.Code<
      Structural.ContainsFiber<n,U,s,d,pu>,
      SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>>:
  Iso.Code{y => x =>
    {Structural.contains_fiber_obj(n,U,s,d,pu,y) ==
     Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x)) : U}}

def cfib_to_head_fib_go(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +pu: U,
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    +xu: U, +hpx: Structural.InContains(n,U,s,d,pu,xu),
    hx: Structural.InHead(n,U,s,d,xu)) ->
    SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>:
  match hx:
    case Structural.Member{b,ob_amb}:
      SpanFamily.Fiber{
        Vertex.Box{RestrictedLink{a,b,pu,xu,oa,
          owned_from_ambient(U,Structural.head_at(n,U,s,d),b,xu,ob_amb),hpx}},
        {==}
      }

def cfib_to_head_fib_at(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +pu: U,
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    y: Structural.ContainsFiber<n,U,s,d,pu>,
    hx: Structural.InHead(n,U,s,d,Structural.contains_fiber_obj(n,U,s,d,pu,y))) ->
    SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>:
  match y:
    case Structural.ContainsFiber{xu,hpx}:
      cfib_to_head_fib_go(n,U,m,s,d,pu,a,oa,xu,hpx,hx)

def cfib_to_head_fib_eq_go(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +pu: U,
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    +xu: U, +hpx: Structural.InContains(n,U,s,d,pu,xu),
    +hx: Structural.InHead(n,U,s,d,xu)) ->
    {xu == Structural.contains_fiber_obj(n,U,s,d,pu,
      head_fib_to_cfib(n,U,m,s,d,pu,a,oa,cfib_to_head_fib_go(n,U,m,s,d,pu,a,oa,xu,hpx,hx))) : U}:
  match hx:
    case Structural.Member{b,ob_amb}:
      {==}

def cfib_to_head_fib_eq(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +pu: U,
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    +y: Structural.ContainsFiber<n,U,s,d,pu>,
    +hx: Structural.InHead(n,U,s,d,Structural.contains_fiber_obj(n,U,s,d,pu,y))) ->
    {Structural.contains_fiber_obj(n,U,s,d,pu,y) ==
     Structural.contains_fiber_obj(n,U,s,d,pu,
      head_fib_to_cfib(n,U,m,s,d,pu,a,oa,cfib_to_head_fib_at(n,U,m,s,d,pu,a,oa,y,hx))) : U}:
  match y:
    case Structural.ContainsFiber{xu,hpx}:
      cfib_to_head_fib_eq_go(n,U,m,s,d,pu,a,oa,xu,hpx,hx)

def cfib_back_vec(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +pu: U,
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    +len: Nat,
    +ys: Finite.Vec(Structural.ContainsFiber<n,U,s,d,pu>,len),
    hs: ContainsHeadsVec(n,U,s,d,pu,len,ys)) ->
    Finite.Vec(SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>,len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          match hs:
            case Finite.Cell{hy,hyt}:
              Finite.Cell{cfib_to_head_fib_at(n,U,m,s,d,pu,a,oa,y,hy),
                cfib_back_vec(n,U,m,s,d,pu,a,oa,p,yt,hyt)}

def cfib_back_rels(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +pu: U,
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    +len: Nat,
    +ys: Finite.Vec(Structural.ContainsFiber<n,U,s,d,pu>,len),
    +hs: ContainsHeadsVec(n,U,s,d,pu,len,ys)) ->
    Batch.Related(Unit,Unit,
      Structural.ContainsFiber<n,U,s,d,pu>,
      SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>,
      Embedding.point(Structural.ContainsFiber<n,U,s,d,pu>),
      Embedding.point(SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>),
      cfib_back_rel_code(n,U,m,s,d,pu,a,oa),
      len,ys,cfib_back_vec(n,U,m,s,d,pu,a,oa,len,ys,hs)):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          match hs:
            case Finite.Cell{hy,hyt}:
              Finite.Cell{
                Iso.Rel{Iso.Witness{cfib_to_head_fib_eq(n,U,m,s,d,pu,a,oa,y,hy)},Ends.Ends{{==},{==}}},
                cfib_back_rels(n,U,m,s,d,pu,a,oa,p,yt,hyt)}

def cfib_back_step(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +pu: U,
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    +len: Nat,
    +ys: Finite.Vec(Structural.ContainsFiber<n,U,s,d,pu>,len),
    +hs: ContainsHeadsVec(n,U,s,d,pu,len,ys)) ->
    Batch.ForwardAt(Unit,Unit,
      Structural.ContainsFiber<n,U,s,d,pu>,
      SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>,
      Embedding.point(Structural.ContainsFiber<n,U,s,d,pu>),
      Embedding.point(SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>),
      cfib_back_rel_code(n,U,m,s,d,pu,a,oa),
      len,ys):
  (cfib_back_vec(n,U,m,s,d,pu,a,oa,len,ys,hs),
   cfib_back_rels(n,U,m,s,d,pu,a,oa,len,ys,hs))

def head_fib_back_embedding(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +pu: U,
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +oa: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a,pu),
    inj_d: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d))),
    bch: BatchContainsHeads(n,U,s)) ->
    Embedding.Embedding<
      Structural.ContainsFiber<n,U,s,d,pu>,
      SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>,
      U,
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>,
      Structural.contains_fiber_key(n,U,s,d,pu),
      BagFiber.key(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_key(
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          Pair.LinkPair<
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
          rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a)>:
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
  +rcode = cfib_back_rel_code(n,U,m,s,d,pu,a,oa)
  Embedding.Embedding{
    rcode,
    len => ys => cfib_back_step(n,U,m,s,d,pu,a,oa,len,ys,bch(d,pu,len,ys)),
    y1 => y2 => x1 => x2 => same => rel1 => rel2 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ContainsFiber<n,U,s,d,pu>,
        SpanFamily.Fiber<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
          Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a>,
        Embedding.point(Structural.ContainsFiber<n,U,s,d,pu>),
        Embedding.point(SpanFamily.Fiber<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
          Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a>),
        rcode,y1,x1,
        Key.Same(
          SpanFamily.Fiber<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
            Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
              RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a>,
          Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
          BagFiber.key(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
            Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
            Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
              RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),
            Arrow.wrap_key(RestrictedLink<U,vp,vd,rc>,
              Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,rel_key(U,vp,vd,rc)),a),
          x1,x2),
        rel1,c1 => ends1 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ContainsFiber<n,U,s,d,pu>,
        SpanFamily.Fiber<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
          Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a>,
        Embedding.point(Structural.ContainsFiber<n,U,s,d,pu>),
        Embedding.point(SpanFamily.Fiber<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
          Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a>),
        rcode,y2,x2,
        Key.Same(
          SpanFamily.Fiber<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
            Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
              RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a>,
          Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
          BagFiber.key(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
            Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
            Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
              RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),
            Arrow.wrap_key(RestrictedLink<U,vp,vd,rc>,
              Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,rel_key(U,vp,vd,rc)),a),
          x1,x2),
        rel2,c2 => ends2 =>
          head_fib_into(n,U,m,s,d,pu,a,oa,inj_d,x1,x2,
            Equal.trans(U,
              Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x1)),
              Structural.contains_fiber_obj(n,U,s,d,pu,y1),
              Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x2)),
              Equal.sym(U,
                Structural.contains_fiber_obj(n,U,s,d,pu,y1),
                Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x1)),
                Structural.unwrap_iso_witness(
                  {Structural.contains_fiber_obj(n,U,s,d,pu,y1) ==
                   Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x1)) : U},c1)),
              Equal.trans(U,
                Structural.contains_fiber_obj(n,U,s,d,pu,y1),
                Structural.contains_fiber_obj(n,U,s,d,pu,y2),
                Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x2)),
                same,
                Structural.unwrap_iso_witness(
                  {Structural.contains_fiber_obj(n,U,s,d,pu,y2) ==
                   Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x2)) : U},c2)))))),
    y1 => y2 => x1 => x2 => same => rel1 => rel2 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ContainsFiber<n,U,s,d,pu>,
        SpanFamily.Fiber<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
          Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a>,
        Embedding.point(Structural.ContainsFiber<n,U,s,d,pu>),
        Embedding.point(SpanFamily.Fiber<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
          Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a>),
        rcode,y1,x1,
        Key.Same(Structural.ContainsFiber<n,U,s,d,pu>,U,
          Structural.contains_fiber_key(n,U,s,d,pu),y1,y2),
        rel1,c1 => ends1 =>
      Structural.with_iso_rel(Unit,Unit,
        Structural.ContainsFiber<n,U,s,d,pu>,
        SpanFamily.Fiber<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
          Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a>,
        Embedding.point(Structural.ContainsFiber<n,U,s,d,pu>),
        Embedding.point(SpanFamily.Fiber<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
          Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a>),
        rcode,y2,x2,
        Key.Same(Structural.ContainsFiber<n,U,s,d,pu>,U,
          Structural.contains_fiber_key(n,U,s,d,pu),y1,y2),
        rel2,c2 => ends2 =>
          Equal.trans(U,
            Structural.contains_fiber_obj(n,U,s,d,pu,y1),
            Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x1)),
            Structural.contains_fiber_obj(n,U,s,d,pu,y2),
            Structural.unwrap_iso_witness(
              {Structural.contains_fiber_obj(n,U,s,d,pu,y1) ==
               Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x1)) : U},c1),
            Equal.trans(U,
              Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x1)),
              Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x2)),
              Structural.contains_fiber_obj(n,U,s,d,pu,y2),
              head_fib_out(n,U,m,s,d,pu,a,oa,x1,x2,same),
              Equal.sym(U,
                Structural.contains_fiber_obj(n,U,s,d,pu,y2),
                Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x2)),
                Structural.unwrap_iso_witness(
                  {Structural.contains_fiber_obj(n,U,s,d,pu,y2) ==
                   Structural.contains_fiber_obj(n,U,s,d,pu,head_fib_to_cfib(n,U,m,s,d,pu,a,oa,x2)) : U},c2))))))
  }

def head_multiplicity_to_mem(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    bch: BatchContainsHeads(n,U,s),
    inj_d1: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d))),
    inj_d2: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d))),
    tm: Dispatch.target_multiplicity(U,Core.row_mult(n,m,d),head_packet(n,U,m,s,d)),
    +pu: U,
    mp: Structural.InHead(n,U,s,parent_or_self(n,m,d),pu)) ->
    Range.InRange(Structural.ContainsFiber<n,U,s,d,pu>,U,
      Structural.contains_fiber_key(n,U,s,d,pu),Core.row_mult(n,m,d)):
  match mp:
    case Structural.Member{a,oa_amb}:
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
      +oa: CarrierOwned(U,vp,a,pu) = owned_from_ambient(U,vp,a,pu,oa_amb)
      Range.transport(
        SpanFamily.Fiber<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
          Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a>,
        Structural.ContainsFiber<n,U,s,d,pu>,
        Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
        U,
        BagFiber.key(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
          Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
          Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),
          Arrow.wrap_key(RestrictedLink<U,vp,vd,rc>,
            Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,rel_key(U,vp,vd,rc)),a),
        Structural.contains_fiber_key(n,U,s,d,pu),
        Core.row_mult(n,m,d),
        head_fib_forth_embedding(n,U,m,s,d,pu,a,oa,inj_d1),
        head_fib_back_embedding(n,U,m,s,d,pu,a,oa,inj_d2,bch),
        tm(a))

# [proof->req~clafer-structural-satisfaction~1]
def head_multiplicity_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    bch: BatchContainsHeads(n,U,s),
    adm1: Structural.Admitted(n,U,s),
    adm2: Structural.Admitted(n,U,s),
    +d: Index.At(n), +p: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    tm: Dispatch.target_multiplicity(U,Core.row_mult(n,m,d),head_packet(n,U,m,s,d)),
    +pu: U, hp_mem: Structural.InHead(n,U,s,p,pu)) ->
    Range.InRange(Structural.ContainsFiber<n,U,s,d,pu>,U,
      Structural.contains_fiber_key(n,U,s,d,pu),Core.row_mult(n,m,d)):
  head_multiplicity_to_mem(n,U,m,s,d,bch,
    vertex_inj(U,Structural.head_at(n,U,s,d),adm1(d)),
    vertex_inj(U,Structural.head_at(n,U,s,d),adm2(d)),
    tm,pu,
    cast_in_head(n,U,s,p,parent_or_self(n,m,d),pu,
      Equal.sym(Index.At(n),parent_or_self(n,m,d),p,parent_or_self_eq(n,m,d,p,hp)),hp_mem))

def head_multiplicity_of_real_go(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +p: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    bch: BatchContainsHeads(n,U,s),
    inj_d1: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d))),
    inj_d2: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d))),
    mults: Structural.Multiplicities(n,U,m,s),
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +pu: U, oa_amb: Ambient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),Fn.identity(U),a,pu)) ->
    Range.InRange(
      SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>,
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>,
      BagFiber.key(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_key(
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          Pair.LinkPair<
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
          rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a),
      Core.row_mult(n,m,d)):
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
  +oa_amb: Ambient.Equal(Vertex.Carrier(U,vp),U,U,Vertex.embedding(U,vp),Fn.identity(U),a,pu) = oa_amb
  +oa: CarrierOwned(U,vp,a,pu) = owned_from_ambient(U,vp,a,pu,oa_amb)
  +hp_mem: Structural.InHead(n,U,s,p,pu) =
    cast_in_head(n,U,s,parent_or_self(n,m,d),p,pu,parent_or_self_eq(n,m,d,p,hp),
      Structural.Member{a,oa_amb})
  Range.transport(
    Structural.ContainsFiber<n,U,s,d,pu>,
    SpanFamily.Fiber<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a>,
    U,
    Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
    Structural.contains_fiber_key(n,U,s,d,pu),
    BagFiber.key(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),
      Arrow.wrap_key(RestrictedLink<U,vp,vd,rc>,
        Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,rel_key(U,vp,vd,rc)),a),
    Core.row_mult(n,m,d),
    head_fib_back_embedding(n,U,m,s,d,pu,a,oa,inj_d1,bch),
    head_fib_forth_embedding(n,U,m,s,d,pu,a,oa,inj_d2),
    mults(d,p,hp,pu,hp_mem))

def head_multiplicity_of_real(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +p: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    bch: BatchContainsHeads(n,U,s),
    inj_d1: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d))),
    inj_d2: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d))),
    mults: Structural.Multiplicities(n,U,m,s),
    +a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    real: &pu: U -> Ambient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),Fn.identity(U),a,pu)) ->
    Range.InRange(
      SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>,
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>,
      BagFiber.key(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_key(
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          Pair.LinkPair<
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
          rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a),
      Core.row_mult(n,m,d)):
  match real:
    case (pu,oa_amb):
      head_multiplicity_of_real_go(n,U,m,s,d,p,hp,bch,inj_d1,inj_d2,mults,a,pu,oa_amb)

# [proof->req~clafer-structural-satisfaction~1]
def head_multiplicity_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    bch: BatchContainsHeads(n,U,s),
    adm_live: Structural.Admitted(n,U,s),
    adm_inj1: Structural.Admitted(n,U,s),
    adm_inj2: Structural.Admitted(n,U,s),
    +d: Index.At(n), +p: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    mults: Structural.Multiplicities(n,U,m,s)) ->
    Dispatch.target_multiplicity(U,Core.row_mult(n,m,d),head_packet(n,U,m,s,d)):
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  a =>
    head_multiplicity_of_real(n,U,m,s,d,p,hp,bch,
      vertex_inj(U,Structural.head_at(n,U,s,d),adm_inj1(d)),
      vertex_inj(U,Structural.head_at(n,U,s,d),adm_inj2(d)),
      mults,a,
      Structural.realize_to_ambient(Vertex.Carrier(U,vp),U,Vertex.embedding(U,vp),a,
        vertex_live(U,vp,adm_live(parent_or_self(n,m,d)))(a)))

# Direct Totality & SingleValuedness on parent_arrow and deref_arrow, plus composite target multiplicity.
def parent_single_valued_at(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), -p: Index.At(n),
    -hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    inj_p: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))),
    +a1: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +b1: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +pu1: U, +xu1: U,
    +oa1: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a1,pu1),
    +ob1: CarrierOwned(U,Structural.head_at(n,U,s,d),b1,xu1),
    +hpx1: Structural.InContains(n,U,s,d,pu1,xu1),
    +a2: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +b2: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +pu2: U, +xu2: U,
    +oa2: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a2,pu2),
    +ob2: CarrierOwned(U,Structural.head_at(n,U,s,d),b2,xu2),
    +hpx2: Structural.InContains(n,U,s,d,pu2,xu2),
    +eb: {b1 == b2 : Vertex.Carrier(U,Structural.head_at(n,U,s,d))},
    up: Structural.UniqueParent(n,U,s,d,xu1)) ->
    Key.Same(
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>,
      Arrow.wrap_key(
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
        rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      Vertex.Box{RestrictedLink{a1,b1,pu1,xu1,oa1,ob1,hpx1}},
      Vertex.Box{RestrictedLink{a2,b2,pu2,xu2,oa2,ob2,hpx2}}):
  match up:
    case (pu0,(hpx0,uniq_u)):
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +ex_u: {xu2 == xu1 : U} =
        owned_same_u(U,vd,b2,b1,xu2,xu1,Equal.sym(Vertex.Carrier(U,vd),b1,b2,eb),ob2,ob1)
      +hpx2_norm: Structural.InContains(n,U,s,d,pu2,xu1) =
        cast_pair_member(U,Structural.contains_at(n,U,s,d),pu2,xu2,pu2,xu1,{==},ex_u,hpx2)
      +ep_u: {pu1 == pu2 : U} = uniq_u(pu1,pu2,hpx1,hpx2_norm)
      +ea: {a1 == a2 : Vertex.Carrier(U,vp)} =
        owned_same_carrier(U,vp,inj_p,a1,a2,pu1,pu2,ep_u,oa1,oa2)
      Arrow.same_backward(
        RestrictedLink<U,vp,vd,Structural.contains_at(n,U,s,d)>,
        Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
        rel_key(U,vp,vd,Structural.contains_at(n,U,s,d)),
        Vertex.Box{RestrictedLink{a1,b1,pu1,xu1,oa1,ob1,hpx1}},
        Vertex.Box{RestrictedLink{a2,b2,pu2,xu2,oa2,ob2,hpx2}},
        Pair.ext(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),a1,a2,b1,b2,ea,eb))

def parent_single_valued(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +p: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    parents: Structural.Parents(n,U,m,s),
    inj_p: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))),
    +bx: Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
    +by: Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
    eb: Ends.EqAt(
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Raw.source(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          Raw.inverse(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))))),
      Raw.source(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          Raw.inverse(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))))),
      bx,by)) ->
    Key.Same(
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>,
      Arrow.wrap_key(
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
        rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      bx,by):
  match bx by:
    case Vertex.Box{RestrictedLink{a1,b1,pu1,xu1,oa1,ob1,hpx1}} Vertex.Box{RestrictedLink{a2,b2,pu2,xu2,oa2,ob2,hpx2}}:
      +hx1: Structural.InHead(n,U,s,d,xu1) =
        Structural.Member{b1,owned_to_ambient(U,Structural.head_at(n,U,s,d),b1,xu1,ob1)}
      parent_single_valued_at(n,U,m,s,d,p,hp,inj_p,
        a1,b1,pu1,xu1,oa1,ob1,hpx1,a2,b2,pu2,xu2,oa2,ob2,hpx2,eb,
        parents(d,p,hp,xu1,hx1))

def deref_single_valued_at(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), -t: Index.At(n),
    -ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    inj_t: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))),
    +a1: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +c1: Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
    +xu1: U, +tu1: U,
    +oa1: CarrierOwned(U,Structural.head_at(n,U,s,d),a1,xu1),
    +oc1: CarrierOwned(U,Structural.head_at(n,U,s,target_or_self(n,m,d)),c1,tu1),
    +hxt1: Structural.InDeref(n,U,s,d,xu1,tu1),
    +a2: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +c2: Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
    +xu2: U, +tu2: U,
    +oa2: CarrierOwned(U,Structural.head_at(n,U,s,d),a2,xu2),
    +oc2: CarrierOwned(U,Structural.head_at(n,U,s,target_or_self(n,m,d)),c2,tu2),
    +hxt2: Structural.InDeref(n,U,s,d,xu2,tu2),
    +ea: {a1 == a2 : Vertex.Carrier(U,Structural.head_at(n,U,s,d))},
    ud: Structural.UniqueDeref(n,U,s,d,xu1)) ->
    Key.Same(
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>>,
      Arrow.wrap_key(
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>,
        rel_key(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      Vertex.Box{RestrictedLink{a1,c1,xu1,tu1,oa1,oc1,hxt1}},
      Vertex.Box{RestrictedLink{a2,c2,xu2,tu2,oa2,oc2,hxt2}}):
  match ud:
    case (tu0,(hxt0,uniq_u)):
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
      +ex_u: {xu2 == xu1 : U} =
        owned_same_u(U,vd,a2,a1,xu2,xu1,Equal.sym(Vertex.Carrier(U,vd),a1,a2,ea),oa2,oa1)
      +hxt2_norm: Structural.InDeref(n,U,s,d,xu1,tu2) =
        cast_pair_member(U,Structural.deref_at(n,U,s,d),xu2,tu2,xu1,tu2,ex_u,{==},hxt2)
      +et_u: {tu1 == tu2 : U} = uniq_u(tu1,tu2,hxt1,hxt2_norm)
      +ec: {c1 == c2 : Vertex.Carrier(U,vt)} =
        owned_same_carrier(U,vt,inj_t,c1,c2,tu1,tu2,et_u,oc1,oc2)
      Arrow.same_backward(
        RestrictedLink<U,vd,vt,Structural.deref_at(n,U,s,d)>,
        Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
        rel_key(U,vd,vt,Structural.deref_at(n,U,s,d)),
        Vertex.Box{RestrictedLink{a1,c1,xu1,tu1,oa1,oc1,hxt1}},
        Vertex.Box{RestrictedLink{a2,c2,xu2,tu2,oa2,oc2,hxt2}},
        Pair.ext(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),a1,a2,c1,c2,ea,ec))

def deref_single_valued(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +t: Index.At(n),
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    refs: Structural.References(n,U,m,s),
    inj_t: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))),
    +bx: Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
    +by: Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
      Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
    ea: Ends.EqAt(
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Raw.source(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
      Raw.source(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
      bx,by)) ->
    Key.Same(
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>>,
      Arrow.wrap_key(
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>,
        rel_key(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      bx,by):
  match bx by:
    case Vertex.Box{RestrictedLink{a1,c1,xu1,tu1,oa1,oc1,hxt1}} Vertex.Box{RestrictedLink{a2,c2,xu2,tu2,oa2,oc2,hxt2}}:
      +hx1: Structural.InHead(n,U,s,d,xu1) =
        Structural.Member{a1,owned_to_ambient(U,Structural.head_at(n,U,s,d),a1,xu1,oa1)}
      deref_single_valued_at(n,U,m,s,d,t,ht,inj_t,
        a1,c1,xu1,tu1,oa1,oc1,hxt1,a2,c2,xu2,tu2,oa2,oc2,hxt2,ea,
        refs(d,t,ht,xu1,hx1))

def parent_total(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    ctyped: Structural.ContainsTyped(n,U,m,s),
    adm_live: Structural.Admitted(n,U,s),
    adm_inj: Structural.Admitted(n,U,s),
    +d: Index.At(n), +p: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    parents: Structural.Parents(n,U,m,s)) ->
    Unary.Total(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))))):
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
  Unique.to_total(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
    Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
    Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
      RestrictedLink<U,vp,vd,rc>,
      Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc))),
    b =>
      parent_one_of_real(n,U,m,s,ctyped,d,p,hp,parents,
        vertex_inj(U,vp,adm_inj(parent_or_self(n,m,d))),b,
        Structural.realize_to_ambient(Vertex.Carrier(U,vd),U,Vertex.embedding(U,vd),b,
          vertex_live(U,vd,adm_live(d))(b))))

def deref_total(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    dtyped: Structural.DerefTyped(n,U,m,s),
    adm_live: Structural.Admitted(n,U,s),
    adm_inj: Structural.Admitted(n,U,s),
    +d: Index.At(n), +t: Index.At(n),
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    refs: Structural.References(n,U,m,s)) ->
    Unary.Total(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))):
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
  +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,d)
  Unique.to_total(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
    Vertex.Box<RestrictedLink<U,vd,vt,rd>>,
    Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
      RestrictedLink<U,vd,vt,rd>,rel_span(U,vd,vt,rd)),
    a =>
      deref_one_of_real(n,U,m,s,dtyped,d,t,ht,refs,
        vertex_inj(U,vt,adm_inj(target_or_self(n,m,d))),a,
        Structural.realize_to_ambient(Vertex.Carrier(U,vd),U,Vertex.embedding(U,vd),a,
          vertex_live(U,vd,adm_live(d))(a))))

# Composite target multiplicity (Bridge.lean line 160).
type DerefStep<-n: Nat, -U: Data, -m: Core.Core<n>, -s: Structural.Configuration<n,U>, -d: Index.At(n), -xu: U> is Data:
  DerefStep{
    +target_u: U,
    +in_deref: Structural.InDeref(n,U,s,d,xu,target_u),
    +in_target_head: Structural.InHead(n,U,s,target_or_self(n,m,d),target_u)
  }

def HeadMembersVec(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>, +d: Index.At(n),
    len: Nat, xs: Finite.Vec(U,len)) -> Data:
  match len:
    case 0n: Unit
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell<Structural.InHead(n,U,s,d,x),HeadMembersVec(n,U,s,d,p,xt)>

def DerefStepsVec(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>, +d: Index.At(n),
    len: Nat, xs: Finite.Vec(U,len)) -> Data:
  match len:
    case 0n: Unit
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell<DerefStep<n,U,m,s,d,x>,DerefStepsVec(n,U,m,s,d,p,xt)>

def BatchDerefTargets(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> @+t: Index.At(n) ->
  {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>} ->
  @+len: Nat -> @+xs: Finite.Vec(U,len) ->
  HeadMembersVec(n,U,s,d,len,xs) ->
  DerefStepsVec(n,U,m,s,d,len,xs)

def head_fib_right_u_step(-U: Data, -vp: Vertex.Code<U>, -vd: Vertex.Code<U>,
    -rc: Vertex.Code<Pair.LinkPair<U,U>>,
    bh: Vertex.Box<RestrictedLink<U,vp,vd,rc>>) -> U:
  match bh:
    case Vertex.Box{RestrictedLink{a1,b1,pu1,xu1,oa1,ob1,hpx1}}: xu1

def head_fib_right_u(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    y: SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>) -> U:
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
  head_fib_right_u_step(U,vp,vd,rc,
    SpanFamily.index(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,y))

def head_fib_right_mem_step(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    +bh: Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>) ->
    Structural.InHead(n,U,s,d,
      head_fib_right_u_step(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),bh)):
  match bh:
    case Vertex.Box{RestrictedLink{a1,b1,pu1,xu1,oa1,ob1,hpx1}}:
      Structural.Member{b1,owned_to_ambient(U,Structural.head_at(n,U,s,d),b1,xu1,ob1)}

def head_fib_right_mem(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +y: SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>) ->
    Structural.InHead(n,U,s,d,head_fib_right_u(n,U,m,s,d,a,y)):
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
  head_fib_right_mem_step(n,U,m,s,d,
    SpanFamily.index(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,y))

def head_fib_us_vec(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +len: Nat,
    +ys: Finite.Vec(SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>,len)) -> Finite.Vec(U,len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          Finite.Cell{head_fib_right_u(n,U,m,s,d,a,y),head_fib_us_vec(n,U,m,s,d,a,p,yt)}

def head_fib_mems_vec(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +len: Nat,
    +ys: Finite.Vec(SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>,len)) ->
    HeadMembersVec(n,U,s,d,len,head_fib_us_vec(n,U,m,s,d,a,len,ys)):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          Finite.Cell{head_fib_right_mem(n,U,m,s,d,a,y),head_fib_mems_vec(n,U,m,s,d,a,p,yt)}

def extend_head_fib_go2(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +a1: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +b1: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +pu1: U, +xu1: U,
    +oa1: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a1,pu1),
    +ob1: CarrierOwned(U,Structural.head_at(n,U,s,d),b1,xu1),
    +hpx1: Structural.InContains(n,U,s,d,pu1,xu1),
    +hs1: {a1 == a : Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))},
    +tu1: U, +hxt1: Structural.InDeref(n,U,s,d,xu1,tu1),
    mt1: Structural.InHead(n,U,s,target_or_self(n,m,d),tu1)) ->
    SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Key.Pullback<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))>,
      Key.composition(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
      a>:
  match mt1:
    case Structural.Member{c1,oc1_amb}:
      SpanFamily.Fiber{
        Key.Pullback{
          Vertex.Box{RestrictedLink{a1,b1,pu1,xu1,oa1,ob1,hpx1}},
          Vertex.Box{RestrictedLink{b1,c1,xu1,tu1,ob1,
            owned_from_ambient(U,Structural.head_at(n,U,s,target_or_self(n,m,d)),c1,tu1,oc1_amb),hxt1}},
          {==}
        },
        hs1
      }

def extend_head_fib_go1(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +bh: Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
    +hs: {rlink_left(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),
      Vertex.unbox(RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,bh)) == a :
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))},
    ds: DerefStep<n,U,m,s,d,
      head_fib_right_u_step(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),bh)>) ->
    SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Key.Pullback<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))>,
      Key.composition(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
      a>:
  match bh:
    case Vertex.Box{RestrictedLink{a1,b1,pu1,xu1,oa1,ob1,hpx1}}:
      match ds:
        case DerefStep{tu1,hxt1,mt1}:
          extend_head_fib_go2(n,U,m,s,d,a,a1,b1,pu1,xu1,oa1,ob1,hpx1,hs,tu1,hxt1,mt1)

def extend_head_fib_at(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +y: SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>,
    +ds: DerefStep<n,U,m,s,d,head_fib_right_u(n,U,m,s,d,a,y)>) ->
    SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Key.Pullback<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))>,
      Key.composition(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
      a>:
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
  extend_head_fib_go1(n,U,m,s,d,a,
    SpanFamily.index(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,y),
    fiber_member(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,y),
    ds)

def extend_head_fib_eq_go2(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +a1: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +b1: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +pu1: U, +xu1: U,
    +oa1: CarrierOwned(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),a1,pu1),
    +ob1: CarrierOwned(U,Structural.head_at(n,U,s,d),b1,xu1),
    +hpx1: Structural.InContains(n,U,s,d,pu1,xu1),
    +hs1: {a1 == a : Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))},
    +tu1: U, +hxt1: Structural.InDeref(n,U,s,d,xu1,tu1),
    +mt1: Structural.InHead(n,U,s,target_or_self(n,m,d),tu1)) ->
    {Key.first(
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      SpanFamily.index(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Key.Pullback<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
            RestrictedLink<U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))>,
        Key.composition(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
            RestrictedLink<U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
        a,extend_head_fib_go2(n,U,m,s,d,a,a1,b1,pu1,xu1,oa1,ob1,hpx1,hs1,tu1,hxt1,mt1))) ==
     Vertex.Box{RestrictedLink{a1,b1,pu1,xu1,oa1,ob1,hpx1}} :
     Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>}:
  match mt1:
    case Structural.Member{c1,oc1_amb}:
      {==}

def extend_head_fib_eq_go1(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +bh: Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
    +hs: {rlink_left(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),
      Vertex.unbox(RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,bh)) == a :
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)))},
    +ds: DerefStep<n,U,m,s,d,
      head_fib_right_u_step(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d),bh)>) ->
    {Key.first(
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      SpanFamily.index(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Key.Pullback<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
            RestrictedLink<U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))>,
        Key.composition(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
            RestrictedLink<U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
        a,extend_head_fib_go1(n,U,m,s,d,a,bh,hs,ds))) ==
     bh :
     Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>}:
  match bh:
    case Vertex.Box{RestrictedLink{a1,b1,pu1,xu1,oa1,ob1,hpx1}}:
      match ds:
        case DerefStep{tu1,hxt1,mt1}:
          extend_head_fib_eq_go2(n,U,m,s,d,a,a1,b1,pu1,xu1,oa1,ob1,hpx1,hs,tu1,hxt1,mt1)

def extend_head_fib_eq(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +y: SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>,
    +ds: DerefStep<n,U,m,s,d,head_fib_right_u(n,U,m,s,d,a,y)>) ->
    {Key.first(
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      SpanFamily.index(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Key.Pullback<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
            RestrictedLink<U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))>,
        Key.composition(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
            RestrictedLink<U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
        a,extend_head_fib_at(n,U,m,s,d,a,y,ds))) ==
     SpanFamily.index(
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a,y) :
     Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
      Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>}:
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
  extend_head_fib_eq_go1(n,U,m,s,d,a,
    SpanFamily.index(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,y),
    fiber_member(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
      Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
        RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),a,y),
    ds)

def extend_head_fib_vec(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +len: Nat,
    +ys: Finite.Vec(SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>,len),
    dss: DerefStepsVec(n,U,m,s,d,len,head_fib_us_vec(n,U,m,s,d,a,len,ys))) ->
    Finite.Vec(SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Key.Pullback<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))>,
      Key.composition(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
      a>,len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          match dss:
            case Finite.Cell{ds,dst}:
              Finite.Cell{extend_head_fib_at(n,U,m,s,d,a,y,ds),
                extend_head_fib_vec(n,U,m,s,d,a,p,yt,dst)}

def extend_head_fib_rels(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +len: Nat,
    +ys: Finite.Vec(SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>,len),
    +dss: DerefStepsVec(n,U,m,s,d,len,head_fib_us_vec(n,U,m,s,d,a,len,ys))) ->
    Batch.Related(Unit,Unit,
      SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Key.Pullback<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
            RestrictedLink<U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))>,
        Key.composition(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
            RestrictedLink<U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
        a>,
      SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>,
      Embedding.point(SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Key.Pullback<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
            RestrictedLink<U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))>,
        Key.composition(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
            RestrictedLink<U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
        a>),
      Embedding.point(SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>),
      CompFiber.relation(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
        a),
      len,extend_head_fib_vec(n,U,m,s,d,a,len,ys,dss),ys):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          match dss:
            case Finite.Cell{ds,dst}:
              Finite.Cell{
                Iso.Rel{Iso.Witness{extend_head_fib_eq(n,U,m,s,d,a,y,ds)},Ends.Ends{{==},{==}}},
                extend_head_fib_rels(n,U,m,s,d,a,p,yt,dst)}

def extend_head_fib_step(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    -a: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    +len: Nat,
    +ys: Finite.Vec(SpanFamily.Fiber<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      a>,len),
    +dss: DerefStepsVec(n,U,m,s,d,len,head_fib_us_vec(n,U,m,s,d,a,len,ys))) ->
    Batch.BackwardAt(Unit,Unit,
      SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Key.Pullback<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
            RestrictedLink<U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))>,
        Key.composition(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
            RestrictedLink<U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
        a>,
      SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>,
      Embedding.point(SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Key.Pullback<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
            RestrictedLink<U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))>,
        Key.composition(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
          Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
              Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
          Arrow.wrap_span(
            Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
            Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
            RestrictedLink<U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
            rel_span(U,Structural.head_at(n,U,s,d),
              Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))),
        a>),
      Embedding.point(SpanFamily.Fiber<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        a>),
      CompFiber.relation(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
        Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        Arrow.wrap_span(
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
          RestrictedLink<U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,d),
            Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
        a),
      len,ys):
  (extend_head_fib_vec(n,U,m,s,d,a,len,ys,dss),
   extend_head_fib_rels(n,U,m,s,d,a,len,ys,dss))

def deref_functional(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed: Structural.Typed(n,U,m,s),
    adm_live: Structural.Admitted(n,U,s),
    adm_inj1: Structural.Admitted(n,U,s),
    adm_inj2: Structural.Admitted(n,U,s),
    refs1: Structural.References(n,U,m,s),
    refs2: Structural.References(n,U,m,s),
    bdt: BatchDerefTargets(n,U,m,s),
    +d: Index.At(n), +t: Index.At(n),
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>}) ->
    CompFiber.Functional<
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      Arrow.wrap_key(
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>,
        rel_key(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))>:
  match typed:
    case (ctyped,dtyped):
      CompFiber.Functional{
        deref_total(n,U,m,s,dtyped,adm_live,adm_inj1,d,t,ht,refs1),
        bx => by => ea =>
          deref_single_valued(n,U,m,s,d,t,ht,refs2,
            vertex_inj(U,Structural.head_at(n,U,s,target_or_self(n,m,d)),adm_inj2(target_or_self(n,m,d))),
            bx,by,ea),
        a => len => ys =>
          extend_head_fib_step(n,U,m,s,d,a,len,ys,
            bdt(d,t,ht,len,head_fib_us_vec(n,U,m,s,d,a,len,ys),head_fib_mems_vec(n,U,m,s,d,a,len,ys)))
      }

def composite_target_multiplicity(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed1: Structural.Typed(n,U,m,s),
    typed2: Structural.Typed(n,U,m,s),
    adms: Structural.Copies(6n,Structural.Admitted(n,U,s)),
    refs1: Structural.References(n,U,m,s),
    refs2: Structural.References(n,U,m,s),
    refs3: Structural.References(n,U,m,s),
    refs4: Structural.References(n,U,m,s),
    bdt1: BatchDerefTargets(n,U,m,s),
    bdt2: BatchDerefTargets(n,U,m,s),
    +d: Index.At(n), +t: Index.At(n),
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    head_mult: Dispatch.target_multiplicity(U,Core.row_mult(n,m,d),head_packet(n,U,m,s,d))) ->
    Dispatch.target_multiplicity(U,Core.row_mult(n,m,d),target_packet(n,U,m,s,d)):
  match adms:
    case (a1,(a2,(a3,(a4,(a5,(a6,rest)))))):
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
      +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
      +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,d)
      biso1 = wrap_pullback_batched_iso(
        Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
        RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
        Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
        Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
        rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd),
        rel_key(U,vp,vd,rc),rel_key(U,vd,vt,rd))
      biso2 = wrap_pullback_batched_iso(
        Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
        RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
        Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
        Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
        rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd),
        rel_key(U,vp,vd,rc),rel_key(U,vd,vt,rd))
      MultTransport.target_forward(
        Vertex.Carrier(U,vp),Vertex.Carrier(U,vt),
        Key.Pullback<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,Vertex.Box<RestrictedLink<U,vd,vt,rd>>,
          Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),
          Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
            RestrictedLink<U,vd,vt,rd>,rel_span(U,vd,vt,rd))>,
        Vertex.Box<Key.Pullback<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
          rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd)>>,
        Pair.LinkPair<
          Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
          Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>>,
        Vertex.Box<Pair.LinkPair<
          Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
          Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>>,
        Key.composition(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,Vertex.Box<RestrictedLink<U,vd,vt,rd>>,
          Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),
          Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
            RestrictedLink<U,vd,vt,rd>,rel_span(U,vd,vt,rd))),
        Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vt),
          Key.Pullback<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
            RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
            rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd)>,
          Key.composition(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
            RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
            rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd))),
        Key.pullback_key(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,Vertex.Box<RestrictedLink<U,vd,vt,rd>>,
          Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
          Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>,
          Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),
          Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
            RestrictedLink<U,vd,vt,rd>,rel_span(U,vd,vt,rd)),
          Arrow.wrap_key(RestrictedLink<U,vp,vd,rc>,
            Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,rel_key(U,vp,vd,rc)),
          Arrow.wrap_key(RestrictedLink<U,vd,vt,rd>,
            Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,rel_key(U,vd,vt,rd))),
        Arrow.wrap_key(
          Key.Pullback<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
            RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
            rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd)>,
          Pair.LinkPair<
            Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
            Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>,
          Key.pullback_key(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
            RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
            Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
            Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
            rel_span(U,vp,vd,rc),rel_span(U,vd,vt,rd),
            rel_key(U,vp,vd,rc),rel_key(U,vd,vt,rd))),
        Core.row_mult(n,m,d),
        biso1,biso2,
        CompFiber.multiplicity_backward(
          Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,Vertex.Box<RestrictedLink<U,vd,vt,rd>>,
          Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
          Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>,
          Arrow.wrap_span(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),
          Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
            RestrictedLink<U,vd,vt,rd>,rel_span(U,vd,vt,rd)),
          Arrow.wrap_key(RestrictedLink<U,vp,vd,rc>,
            Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,rel_key(U,vp,vd,rc)),
          Arrow.wrap_key(RestrictedLink<U,vd,vt,rd>,
            Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,rel_key(U,vd,vt,rd)),
          Core.row_mult(n,m,d),
          rel_wrap_respect(U,vp,vd,rc),
          rel_wrap_respect(U,vp,vd,rc),
          deref_functional(n,U,m,s,typed1,a1,a2,a3,refs1,refs2,bdt1,d,t,ht),
          deref_functional(n,U,m,s,typed2,a4,a5,a6,refs3,refs4,bdt2,d,t,ht),
          head_mult))

# Two-component literal key <-> Structural.Keys (Bridge.lean: key_local_iff).
def with_pair_shared(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A, -a2: A, -R: Type,
    sh: PairKey.Shared<A,B,H,q,a,a2>,
    k: @+val: B -> PairKey.Point<A,B,H,q,a,val> -> PairKey.Point<A,B,H,q,a2,val> -> R) -> R:
  match sh:
    case PairKey.Shared{val,l,r}: k(val,l,r)

def parent_pair_inputs(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +p: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    ps: Structural.Copies(6n,Structural.Parents(n,U,m,s)),
    adms: Structural.Copies(6n,Structural.Admitted(n,U,s))) ->
    PairKey.Inputs<
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d))>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))),
      Arrow.wrap_key(
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
        rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))>:
  match ps:
    case (pa1,(pa2,(pa3,(pa4,(pa5,(pa6,pr)))))):
      match adms:
        case (a1,(a2,(a3,(a4,(a5,(a6,ar)))))):
          +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
          +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
          +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
          +pos: Index.At(n) = parent_or_self(n,m,d)
          PairKey.Inputs{
            (bx => by => eb => parent_single_valued(n,U,m,s,d,p,hp,pa1,vertex_inj(U,vp,a1(pos)),bx,by,eb),
             inv_rel_wrap_respect(U,vp,vd,rc)),
            (bx => by => eb => parent_single_valued(n,U,m,s,d,p,hp,pa2,vertex_inj(U,vp,a2(pos)),bx,by,eb),
             inv_rel_wrap_respect(U,vp,vd,rc)),
            (bx => by => eb => parent_single_valued(n,U,m,s,d,p,hp,pa3,vertex_inj(U,vp,a3(pos)),bx,by,eb),
             inv_rel_wrap_respect(U,vp,vd,rc)),
            (bx => by => eb => parent_single_valued(n,U,m,s,d,p,hp,pa4,vertex_inj(U,vp,a4(pos)),bx,by,eb),
             inv_rel_wrap_respect(U,vp,vd,rc)),
            bx => by => eb => parent_single_valued(n,U,m,s,d,p,hp,pa5,vertex_inj(U,vp,a5(pos)),bx,by,eb),
            bx => by => eb => parent_single_valued(n,U,m,s,d,p,hp,pa6,vertex_inj(U,vp,a6(pos)),bx,by,eb)
          }

def deref_pair_inputs(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +t: Index.At(n),
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    rs: Structural.Copies(6n,Structural.References(n,U,m,s)),
    adms: Structural.Copies(6n,Structural.Admitted(n,U,s))) ->
    PairKey.Inputs<
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      Arrow.wrap_key(
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>,
        rel_key(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)))>:
  match rs:
    case (rf1,(rf2,(rf3,(rf4,(rf5,(rf6,rr)))))):
      match adms:
        case (a1,(a2,(a3,(a4,(a5,(a6,ar)))))):
          +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
          +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
          +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,d)
          +tos: Index.At(n) = target_or_self(n,m,d)
          PairKey.Inputs{
            (bx => by => ea => deref_single_valued(n,U,m,s,d,t,ht,rf1,vertex_inj(U,vt,a1(tos)),bx,by,ea),
             rel_wrap_respect(U,vd,vt,rd)),
            (bx => by => ea => deref_single_valued(n,U,m,s,d,t,ht,rf2,vertex_inj(U,vt,a2(tos)),bx,by,ea),
             rel_wrap_respect(U,vd,vt,rd)),
            (bx => by => ea => deref_single_valued(n,U,m,s,d,t,ht,rf3,vertex_inj(U,vt,a3(tos)),bx,by,ea),
             rel_wrap_respect(U,vd,vt,rd)),
            (bx => by => ea => deref_single_valued(n,U,m,s,d,t,ht,rf4,vertex_inj(U,vt,a4(tos)),bx,by,ea),
             rel_wrap_respect(U,vd,vt,rd)),
            bx => by => ea => deref_single_valued(n,U,m,s,d,t,ht,rf5,vertex_inj(U,vt,a5(tos)),bx,by,ea),
            bx => by => ea => deref_single_valued(n,U,m,s,d,t,ht,rf6,vertex_inj(U,vt,a6(tos)),bx,by,ea)
          }

def key_to_bag_par_mp(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +p: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    ps: Structural.Copies(6n,Structural.Parents(n,U,m,s)),
    adms: Structural.Copies(6n,Structural.Admitted(n,U,s)),
    +xu: U, +yu: U,
    +x: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +y: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +ox: CarrierOwned(U,Structural.head_at(n,U,s,d),x,xu),
    +oy: CarrierOwned(U,Structural.head_at(n,U,s,d),y,yu),
    +pu: U, +hpx: Structural.InContains(n,U,s,d,pu,xu), +hpy: Structural.InContains(n,U,s,d,pu,yu),
    mp: Structural.InHead(n,U,s,parent_or_self(n,m,d),pu)) ->
    PairPacket.Bags(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
      Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
      Raw.inverse(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
      x,y):
  match mp:
    case Structural.Member{a,oa_amb}:
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
      +oa: CarrierOwned(U,vp,a,pu) = owned_from_ambient(U,vp,a,pu,oa_amb)
      PairKey.bag_of_shared(
        Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
        Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
        Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
        Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
          RestrictedLink<U,vp,vd,rc>,
          Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc))),
        Arrow.wrap_key(RestrictedLink<U,vp,vd,rc>,
          Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,rel_key(U,vp,vd,rc)),
        x,y,a,
        parent_pair_inputs(n,U,m,s,d,p,hp,ps,adms),
        PairKey.point_of_red(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
          Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
            RestrictedLink<U,vp,vd,rc>,
            Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
              RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc))),
          x,a,(Vertex.Box{RestrictedLink{a,x,pu,xu,oa,ox,hpx}},({==},{==}))),
        PairKey.point_of_red(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
          Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
          Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
            RestrictedLink<U,vp,vd,rc>,
            Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
              RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc))),
          y,a,(Vertex.Box{RestrictedLink{a,y,pu,yu,oa,oy,hpy}},({==},{==}))))

def key_to_bag_par_go(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    ctyped: Structural.ContainsTyped(n,U,m,s),
    +d: Index.At(n), +p: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    ps: Structural.Copies(6n,Structural.Parents(n,U,m,s)),
    adms: Structural.Copies(6n,Structural.Admitted(n,U,s)),
    +xu: U, +yu: U,
    +x: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +y: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +ox: CarrierOwned(U,Structural.head_at(n,U,s,d),x,xu),
    +oy: CarrierOwned(U,Structural.head_at(n,U,s,d),y,yu),
    +pu: U, +hpx: Structural.InContains(n,U,s,d,pu,xu), +hpy: Structural.InContains(n,U,s,d,pu,yu)) ->
    PairPacket.Bags(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
      Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
      Raw.inverse(
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
      rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
      x,y):
  key_to_bag_par_mp(n,U,m,s,d,p,hp,ps,adms,xu,yu,x,y,ox,oy,pu,hpx,hpy,
    parent_typed_member(n,U,m,s,ctyped,d,pu,xu,hpx))

def key_to_bag_der_mt(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +t: Index.At(n),
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    rs: Structural.Copies(6n,Structural.References(n,U,m,s)),
    adms: Structural.Copies(6n,Structural.Admitted(n,U,s)),
    +xu: U, +yu: U,
    +x: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +y: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +ox: CarrierOwned(U,Structural.head_at(n,U,s,d),x,xu),
    +oy: CarrierOwned(U,Structural.head_at(n,U,s,d),y,yu),
    +tu: U, +hxt: Structural.InDeref(n,U,s,d,xu,tu), +hyt: Structural.InDeref(n,U,s,d,yu,tu),
    mt: Structural.InHead(n,U,s,target_or_self(n,m,d),tu)) ->
    PairPacket.Bags(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
      Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>,
      rel_span(U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
      rel_key(U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
      x,y):
  match mt:
    case Structural.Member{c,oc_amb}:
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
      +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,d)
      +oc: CarrierOwned(U,vt,c,tu) = owned_from_ambient(U,vt,c,tu,oc_amb)
      PairKey.bag_of_shared(
        Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
        Vertex.Box<RestrictedLink<U,vd,vt,rd>>,
        Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>,
        Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          RestrictedLink<U,vd,vt,rd>,rel_span(U,vd,vt,rd)),
        Arrow.wrap_key(RestrictedLink<U,vd,vt,rd>,
          Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,rel_key(U,vd,vt,rd)),
        x,y,c,
        deref_pair_inputs(n,U,m,s,d,t,ht,rs,adms),
        PairKey.point_of_red(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          Vertex.Box<RestrictedLink<U,vd,vt,rd>>,
          Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
            RestrictedLink<U,vd,vt,rd>,rel_span(U,vd,vt,rd)),
          x,c,(Vertex.Box{RestrictedLink{x,c,xu,tu,ox,oc,hxt}},({==},{==}))),
        PairKey.point_of_red(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          Vertex.Box<RestrictedLink<U,vd,vt,rd>>,
          Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
            RestrictedLink<U,vd,vt,rd>,rel_span(U,vd,vt,rd)),
          y,c,(Vertex.Box{RestrictedLink{y,c,yu,tu,oy,oc,hyt}},({==},{==}))))

def key_to_bag_der_go(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    dtyped: Structural.DerefTyped(n,U,m,s),
    +d: Index.At(n), +t: Index.At(n),
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    rs: Structural.Copies(6n,Structural.References(n,U,m,s)),
    adms: Structural.Copies(6n,Structural.Admitted(n,U,s)),
    +xu: U, +yu: U,
    +x: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +y: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +ox: CarrierOwned(U,Structural.head_at(n,U,s,d),x,xu),
    +oy: CarrierOwned(U,Structural.head_at(n,U,s,d),y,yu),
    +tu: U, +hxt: Structural.InDeref(n,U,s,d,xu,tu), +hyt: Structural.InDeref(n,U,s,d,yu,tu)) ->
    PairPacket.Bags(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
      Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>,
      rel_span(U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
      rel_key(U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
      x,y):
  key_to_bag_der_mt(n,U,m,s,d,t,ht,rs,adms,xu,yu,x,y,ox,oy,tu,hxt,hyt,
    deref_typed_member(n,U,m,s,dtyped,d,xu,tu,hxt))

def key_to_bags_branch(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed: Structural.Typed(n,U,m,s),
    +d: Index.At(n), +p: Index.At(n), +t: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    ps: Structural.Copies(6n,Structural.Parents(n,U,m,s)),
    rs: Structural.Copies(6n,Structural.References(n,U,m,s)),
    adms: Structural.Copies(6n,Structural.Admitted(n,U,s)),
    +xu: U, +yu: U,
    +x: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +y: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +ox: CarrierOwned(U,Structural.head_at(n,U,s,d),x,xu),
    +oy: CarrierOwned(U,Structural.head_at(n,U,s,d),y,yu),
    +i: Index.At(2n),
    br: Choice.Branch(Structural.SameParent<n,U,s,d,xu,yu>,Structural.SameDeref<n,U,s,d,xu,yu>,i)) ->
    Choice.Branch(
      PairPacket.Bags(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
        x,y),
      PairPacket.Bags(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
        rel_key(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
        x,y),
      i):
  match typed:
    case (ctyped,dtyped):
      match i:
        case Index.ZeroIndex{}:
          match br:
            case Structural.SameParent{pu,hpx,hpy}:
              key_to_bag_par_go(n,U,m,s,ctyped,d,p,hp,ps,adms,xu,yu,x,y,ox,oy,pu,hpx,hpy)
        case Index.NextIndex{j}:
          match br:
            case Structural.SameDeref{tu,hxt,hyt}:
              key_to_bag_der_go(n,U,m,s,dtyped,d,t,ht,rs,adms,xu,yu,x,y,ox,oy,tu,hxt,hyt)

# [proof->req~clafer-structural-satisfaction~1]
def key_local_to_keys(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed: Structural.Typed(n,U,m,s),
    ps: Structural.Copies(6n,Structural.Parents(n,U,m,s)),
    rs: Structural.Copies(6n,Structural.References(n,U,m,s)),
    adms: Structural.Copies(6n,Structural.Admitted(n,U,s)),
    +d: Index.At(n), +p: Index.At(n), +t: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    key: Dispatch.key(U,2n,key_packet(n,U,m,s,d)),
    +xu: U, +yu: U,
    ant: Structural.KeyAntecedent(n,U,s,d,xu,yu)) -> {xu == yu : U}:
  match ant:
    case (Structural.Member{x,ox_amb},(Structural.Member{y,oy_amb},sel)):
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
      +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
      +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,d)
      +ox: CarrierOwned(U,vd,x,xu) = owned_from_ambient(U,vd,x,xu,ox_amb)
      +oy: CarrierOwned(U,vd,y,yu) = owned_from_ambient(U,vd,y,yu,oy_amb)
      +exy: {x == y : Vertex.Carrier(U,vd)} =
        PairPacket.choice_of_key(U,vd,vp,vt,
          RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
          Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
          Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
          Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),
          rel_span(U,vd,vt,rd),
          rel_key(U,vp,vd,rc),rel_key(U,vd,vt,rd),
          key)(x,y,i => key_to_bags_branch(n,U,m,s,typed,d,p,t,hp,ht,ps,rs,adms,xu,yu,x,y,ox,oy,i,sel(i)))
      owned_same_u(U,vd,x,y,xu,yu,exy,ox,oy)

def shared_parent_to_same(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +xu: U, +yu: U,
    +x: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +y: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +ox: CarrierOwned(U,Structural.head_at(n,U,s,d),x,xu),
    +oy: CarrierOwned(U,Structural.head_at(n,U,s,d),y,yu),
    +p_car: Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
    red_x: Raw.Red(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))),
      x,p_car),
    red_y: Raw.Red(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
        Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)))),
      y,p_car)) ->
    Structural.SameParent<n,U,s,d,xu,yu>:
  match red_x:
    case (Vertex.Box{RestrictedLink{a1,b1,pu1,xu1,oa1,ob1,hpx1}},(hb1,ha1)):
      match red_y:
        case (Vertex.Box{RestrictedLink{a2,b2,pu2,yu2,oa2,ob2,hpy2}},(hb2,ha2)):
          +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
          +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
          +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
          +ex1: {xu1 == xu : U} = owned_same_u(U,vd,b1,x,xu1,xu,hb1,ob1,ox)
          +ey2: {yu2 == yu : U} = owned_same_u(U,vd,b2,y,yu2,yu,hb2,ob2,oy)
          +ea21: {a2 == a1 : Vertex.Carrier(U,vp)} =
            Equal.trans(Vertex.Carrier(U,vp),a2,p_car,a1,ha2,Equal.sym(Vertex.Carrier(U,vp),a1,p_car,ha1))
          +ep21: {pu2 == pu1 : U} = owned_same_u(U,vp,a2,a1,pu2,pu1,ea21,oa2,oa1)
          Structural.SameParent{
            pu1,
            cast_pair_member(U,rc,pu1,xu1,pu1,xu,{==},ex1,hpx1),
            cast_pair_member(U,rc,pu2,yu2,pu1,yu,ep21,ey2,hpy2)
          }

def shared_deref_to_same(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +xu: U, +yu: U,
    +x: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +y: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +ox: CarrierOwned(U,Structural.head_at(n,U,s,d),x,xu),
    +oy: CarrierOwned(U,Structural.head_at(n,U,s,d),y,yu),
    +t_car: Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
    red_x: Raw.Red(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      x,t_car),
    red_y: Raw.Red(
      Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
      Vertex.Box<RestrictedLink<U,Structural.head_at(n,U,s,d),
        Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>>,
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d))),
      y,t_car)) ->
    Structural.SameDeref<n,U,s,d,xu,yu>:
  match red_x:
    case (Vertex.Box{RestrictedLink{a1,c1,xu1,tu1,oa1,oc1,hxt1}},(ha1,hc1)):
      match red_y:
        case (Vertex.Box{RestrictedLink{a2,c2,yu2,tu2,oa2,oc2,hyt2}},(ha2,hc2)):
          +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
          +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
          +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,d)
          +ex1: {xu1 == xu : U} = owned_same_u(U,vd,a1,x,xu1,xu,ha1,oa1,ox)
          +ey2: {yu2 == yu : U} = owned_same_u(U,vd,a2,y,yu2,yu,ha2,oa2,oy)
          +ec21: {c2 == c1 : Vertex.Carrier(U,vt)} =
            Equal.trans(Vertex.Carrier(U,vt),c2,t_car,c1,hc2,Equal.sym(Vertex.Carrier(U,vt),c1,t_car,hc1))
          +et21: {tu2 == tu1 : U} = owned_same_u(U,vt,c2,c1,tu2,tu1,ec21,oc2,oc1)
          Structural.SameDeref{
            tu1,
            cast_pair_member(U,rd,xu1,tu1,xu,tu1,ex1,{==},hxt1),
            cast_pair_member(U,rd,yu2,tu2,yu,tu1,ey2,et21,hyt2)
          }

def key_of_bags_branch(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed: Structural.Typed(n,U,m,s),
    adm_live: Structural.Admitted(n,U,s),
    adm_inj: Structural.Admitted(n,U,s),
    parents: Structural.Parents(n,U,m,s),
    refs: Structural.References(n,U,m,s),
    +d: Index.At(n), +p: Index.At(n), +t: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    +xu: U, +yu: U,
    +x: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +y: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +ox: CarrierOwned(U,Structural.head_at(n,U,s,d),x,xu),
    +oy: CarrierOwned(U,Structural.head_at(n,U,s,d),y,yu),
    +i: Index.At(2n),
    br: Choice.Branch(
      PairPacket.Bags(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
        x,y),
      PairPacket.Bags(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
        rel_key(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
        x,y),
      i)) ->
    Choice.Branch(Structural.SameParent<n,U,s,d,xu,yu>,Structural.SameDeref<n,U,s,d,xu,yu>,i):
  match typed:
    case (ctyped,dtyped):
      match i:
        case Index.ZeroIndex{}:
          +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
          +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
          +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
          with_pair_shared(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
            Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
            Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
              RestrictedLink<U,vp,vd,rc>,
              Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
                RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc))),
            x,y,Structural.SameParent<n,U,s,d,xu,yu>,
            PairKey.shared(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
              Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
              Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
              Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
                RestrictedLink<U,vp,vd,rc>,
                Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
                  RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc))),
              Arrow.wrap_key(RestrictedLink<U,vp,vd,rc>,
                Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,rel_key(U,vp,vd,rc)),
              x,y,
              parent_total(n,U,m,s,ctyped,adm_live,adm_inj,d,p,hp,parents),
              box_rlink_left(U,vp,vd,rc),
              br),
            p_car => pt_x => pt_y =>
              shared_parent_to_same(n,U,m,s,d,xu,yu,x,y,ox,oy,p_car,
                PairKey.point_red(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
                  Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
                  Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
                    RestrictedLink<U,vp,vd,rc>,
                    Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
                      RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc))),
                  x,p_car,pt_x),
                PairKey.point_red(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
                  Vertex.Box<RestrictedLink<U,vp,vd,rc>>,
                  Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
                    RestrictedLink<U,vp,vd,rc>,
                    Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
                      RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc))),
                  y,p_car,pt_y)))
        case Index.NextIndex{j}:
          +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
          +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
          +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,d)
          with_pair_shared(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
            Vertex.Box<RestrictedLink<U,vd,vt,rd>>,
            Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
              RestrictedLink<U,vd,vt,rd>,rel_span(U,vd,vt,rd)),
            x,y,Structural.SameDeref<n,U,s,d,xu,yu>,
            PairKey.shared(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
              Vertex.Box<RestrictedLink<U,vd,vt,rd>>,
              Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>,
              Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
                RestrictedLink<U,vd,vt,rd>,rel_span(U,vd,vt,rd)),
              Arrow.wrap_key(RestrictedLink<U,vd,vt,rd>,
                Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,rel_key(U,vd,vt,rd)),
              x,y,
              deref_total(n,U,m,s,dtyped,adm_live,adm_inj,d,t,ht,refs),
              box_rlink_right(U,vd,vt,rd),
              br),
            t_car => pt_x => pt_y =>
              shared_deref_to_same(n,U,m,s,d,xu,yu,x,y,ox,oy,t_car,
                PairKey.point_red(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
                  Vertex.Box<RestrictedLink<U,vd,vt,rd>>,
                  Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
                    RestrictedLink<U,vd,vt,rd>,rel_span(U,vd,vt,rd)),
                  x,t_car,pt_x),
                PairKey.point_red(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
                  Vertex.Box<RestrictedLink<U,vd,vt,rd>>,
                  Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
                    RestrictedLink<U,vd,vt,rd>,rel_span(U,vd,vt,rd)),
                  y,t_car,pt_y)))

def key_local_of_real_go(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +p: Index.At(n), +t: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    typed: Structural.Typed(n,U,m,s),
    adm_live: Structural.Admitted(n,U,s),
    adm_inj_branch: Structural.Admitted(n,U,s),
    inj_d: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d))),
    parents: Structural.Parents(n,U,m,s),
    refs: Structural.References(n,U,m,s),
    keys: Structural.Keys(n,U,m,s),
    +x: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +y: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +xu: U, +yu: U,
    ox_amb: Ambient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),x,xu),
    oy_amb: Ambient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),y,yu),
    sel_bags: Choice.Select(
      PairPacket.Bags(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
        x,y),
      PairPacket.Bags(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
        rel_key(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
        x,y))) ->
    {x == y : Vertex.Carrier(U,Structural.head_at(n,U,s,d))}:
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +ox_amb: Ambient.Equal(Vertex.Carrier(U,vd),U,U,Vertex.embedding(U,vd),Fn.identity(U),x,xu) = ox_amb
  +oy_amb: Ambient.Equal(Vertex.Carrier(U,vd),U,U,Vertex.embedding(U,vd),Fn.identity(U),y,yu) = oy_amb
  +ox: CarrierOwned(U,vd,x,xu) = owned_from_ambient(U,vd,x,xu,ox_amb)
  +oy: CarrierOwned(U,vd,y,yu) = owned_from_ambient(U,vd,y,yu,oy_amb)
  +eu: {xu == yu : U} =
    keys(d,hk,xu,yu,
      (Structural.Member{x,ox_amb},
       (Structural.Member{y,oy_amb},
        i => key_of_bags_branch(n,U,m,s,typed,adm_live,adm_inj_branch,parents,refs,d,p,t,hp,ht,xu,yu,x,y,ox,oy,i,sel_bags(i)))))
  owned_same_carrier(U,vd,inj_d,x,y,xu,yu,eu,ox,oy)

def key_local_of_real(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +p: Index.At(n), +t: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>},
    typed: Structural.Typed(n,U,m,s),
    adm_live: Structural.Admitted(n,U,s),
    adm_inj_branch: Structural.Admitted(n,U,s),
    inj_d: Ambient.Injective(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d))),
    parents: Structural.Parents(n,U,m,s),
    refs: Structural.References(n,U,m,s),
    keys: Structural.Keys(n,U,m,s),
    +x: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    +y: Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
    rx: &xu: U -> Ambient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),x,xu),
    ry: &yu: U -> Ambient.Equal(Vertex.Carrier(U,Structural.head_at(n,U,s,d)),U,U,
      Vertex.embedding(U,Structural.head_at(n,U,s,d)),Fn.identity(U),y,yu),
    sel_bags: Choice.Select(
      PairPacket.Bags(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d))>,
        Raw.inverse(
          Vertex.Carrier(U,Structural.head_at(n,U,s,parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          RestrictedLink<U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)>,
          rel_span(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
            Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d))),
        rel_key(U,Structural.head_at(n,U,s,parent_or_self(n,m,d)),
          Structural.head_at(n,U,s,d),Structural.contains_at(n,U,s,d)),
        x,y),
      PairPacket.Bags(
        Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d))),
        RestrictedLink<U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,s,d)),
          Vertex.Carrier(U,Structural.head_at(n,U,s,target_or_self(n,m,d)))>,
        rel_span(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
        rel_key(U,Structural.head_at(n,U,s,d),
          Structural.head_at(n,U,s,target_or_self(n,m,d)),Structural.deref_at(n,U,s,d)),
        x,y))) ->
    {x == y : Vertex.Carrier(U,Structural.head_at(n,U,s,d))}:
  match rx:
    case (xu,ox_amb):
      match ry:
        case (yu,oy_amb):
          key_local_of_real_go(n,U,m,s,d,p,t,hk,hp,ht,
            typed,adm_live,adm_inj_branch,inj_d,parents,refs,keys,
            x,y,xu,yu,ox_amb,oy_amb,sel_bags)

# [proof->req~clafer-structural-satisfaction~1]
def key_local_of_keys(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed: Structural.Typed(n,U,m,s),
    adms: Structural.Copies(5n,Structural.Admitted(n,U,s)),
    parents: Structural.Parents(n,U,m,s),
    refs: Structural.References(n,U,m,s),
    keys: Structural.Keys(n,U,m,s),
    +d: Index.At(n), +p: Index.At(n), +t: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>}) ->
    Dispatch.key(U,2n,key_packet(n,U,m,s,d)):
  match adms:
    case (a1,(a2,(a3,(a4,(a5,rest))))):
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,parent_or_self(n,m,d))
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +vt: Vertex.Code<U> = Structural.head_at(n,U,s,target_or_self(n,m,d))
      +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,d)
      +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,d)
      PairPacket.key_of_choice(U,vd,vp,vt,
        RestrictedLink<U,vp,vd,rc>,RestrictedLink<U,vd,vt,rd>,
        Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
        Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
        Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          RestrictedLink<U,vp,vd,rc>,rel_span(U,vp,vd,rc)),
        rel_span(U,vd,vt,rd),
        rel_key(U,vp,vd,rc),rel_key(U,vd,vt,rd),
        x => y => sel_bags =>
          key_local_of_real(n,U,m,s,d,p,t,hk,hp,ht,
            typed,a1,a2,
            vertex_inj(U,vd,a3(d)),
            parents,refs,keys,x,y,
            Structural.realize_to_ambient(Vertex.Carrier(U,vd),U,Vertex.embedding(U,vd),x,
              vertex_live(U,vd,a4(d))(x)),
            Structural.realize_to_ambient(Vertex.Carrier(U,vd),U,Vertex.embedding(U,vd),y,
              vertex_live(U,vd,a5(d))(y)),
            sel_bags))


