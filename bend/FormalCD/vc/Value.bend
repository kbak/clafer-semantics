import Base
import ./Inherited.bend as Inherited
import ../integer/Integer.bend as Z
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/support/Core.bend as Key
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/bagkeys/Fiber.bend as Fiber
import ../../DPGraph/inclusion/Inclusion.bend as Inclusion
import ../../DPGraph/multiplicity/Meaning.bend as Multiplicity
import ../../DPGraph/navigation/One.bend as One

# All fields certify these same fixed maps; no server/cover/inverse premise.
# [impl->req~formalcd-vc-semantics~1]
type Inputs<-U: Data, -A: Data, -C: Data, -B: Data, -H: Data, -V: Data, -I: Data, -J: Data,
            -c: Inherited.Code<A,C,B,H,V>, -ik: Fn.Code<H,I>, -vk: Fn.Code<V,J>, -fa: Fn.Code<A,U>, -fc: Fn.Code<C,U>> is Type:
  Inputs{inclusion: Inclusion.Inclusion(U,A,C,H,I,Inherited.inclusion(A,C,B,H,V,c),ik,fa,fc),
    version: Multiplicity.TargetMultiplicity(C,B,V,J,Inherited.version(A,C,B,H,V,c),vk,One.range()),
    inclusion_respects: Key.Respect(A,C,H,I,Inherited.inclusion(A,C,B,H,V,c),ik),
    version_respects: Key.Respect(C,B,V,J,Inherited.version(A,C,B,H,V,c),vk),
    values: Fn.Realizes(V,Z.Integer,Inherited.link_value(A,C,B,H,V,c))}

# The source of the competing version link is the chosen component object.
def owned_version(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data,
  +inc: Raw.Code<A,C,H>, +ver: Raw.Code<C,B,V>, -i: H, -j: H, -w: V, -component: C,
  target: Ends.EqAt(H,C,C,Raw.target(A,C,H,inc),Fn.identity(C),i,component),
  same: Ends.Ends<A,C,H,H,inc,inc,i,j>, joined: Key.Matching(A,C,B,H,V,inc,ver,j,w)) -> Family.Member(C,B,V,ver,component,w):
  match inc ver:
    case Raw.Code{isource,Fn.Code{it}} Raw.Code{Fn.Code{vs},vt}:
      match same:
        case Ends.Ends{s,t}:
          Equal.trans(C,vs(w),it(j),component,Equal.sym(C,it(j),vs(w),joined),
            Equal.trans(C,it(j),it(i),component,Equal.sym(C,it(i),it(j),t),target))

# Decoding is a fixed function, so equal original-link endpoints give equal values.
def same_value(-C: Data, -B: Data, -V: Data, +ver: Raw.Code<C,B,V>, +decode: Fn.Code<B,Z.Integer>,
  -v: V, -w: V, -n: Z.Integer, -m: Z.Integer,
  same: Ends.Ends<C,B,V,V,ver,ver,v,w>,
  first: Fn.At(V,Z.Integer,Fn.compose(V,B,Z.Integer,Raw.target(C,B,V,ver),decode),v,n),
  second: Fn.At(V,Z.Integer,Fn.compose(V,B,Z.Integer,Raw.target(C,B,V,ver),decode),w,m)) -> {m == n : Z.Integer}:
  match ver decode:
    case Raw.Code{vs,Fn.Code{vt}} Fn.Code{d}:
      match same:
        case Ends.Ends{s,t}:
          Equal.trans(Z.Integer,m,d(vt(w)),n,second,Equal.trans(Z.Integer,d(vt(w)),d(vt(v)),n,
            Equal.cong(B,Z.Integer,d,vt(w),vt(v),Equal.sym(B,vt(v),vt(w),t)),Equal.sym(Z.Integer,n,d(vt(v)),first)))

def unique_witness(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data, -I: Data, -J: Data,
  +c: Inherited.Code<A,C,B,H,V>, +ik: Fn.Code<H,I>, +vk: Fn.Code<V,J>, -a: A,
  +i: H, +component: C, +owned: Family.Member(A,C,H,Inherited.inclusion(A,C,B,H,V,c),a,i),
  +target: Ends.EqAt(H,C,C,Raw.target(A,C,H,Inherited.inclusion(A,C,B,H,V,c)),Fn.identity(C),i,component),
  unique: Inclusion.UniqueAt(A,C,H,I,Inherited.inclusion(A,C,B,H,V,c),ik,a),
  ir: Key.Respect(A,C,H,I,Inherited.inclusion(A,C,B,H,V,c),ik),
  vr: Key.Respect(C,B,V,J,Inherited.version(A,C,B,H,V,c),vk),
  +v: Family.Fiber<C,B,V,Inherited.version(A,C,B,H,V,c),component>,
  single: One.Single(Family.Fiber<C,B,V,Inherited.version(A,C,B,H,V,c),component>,J,Fiber.key(C,B,V,J,Inherited.version(A,C,B,H,V,c),vk,component)),
  -n: Z.Integer, decoded: Inherited.Decoded(A,C,B,H,V,c,Family.index(C,B,V,Inherited.version(A,C,B,H,V,c),component,v),n),
  +m: Z.Integer, witness: Inherited.Witness<A,C,B,H,V,c,a,m>) -> {m == n : Z.Integer}:
  match c vk:
    case Inherited.Code{inc,ver,decode} Fn.Code{vkf}:
      match witness:
        case Inherited.Witness{j,w,source,joined,value}:
          same_value(C,B,V,ver,decode,Family.index(C,B,V,ver,component,v),w,n,m,
            vr(Family.index(C,B,V,ver,component,v),w,single(v,Family.Fiber{w,owned_version(A,C,B,H,V,inc,ver,i,j,w,component,target,ir(i,j,unique(i,j,owned,source)),joined)})),Inherited.decoded_at(A,C,B,H,V,c,Family.index(C,B,V,ver,component,v),n,decoded),Inherited.decoded_at(A,C,B,H,V,c,w,m,value))

def observe(-V: Data, -T: Type, +code: Fn.Code<V,Z.Integer>, -v: V,
  finish: @+n: Z.Integer -> Fn.At(V,Z.Integer,code,v,n) -> T,
  result: Fn.RealizationAt(V,Z.Integer,code,v)) -> T:
  match code:
    case Fn.Code{f}:
      match result:
        case (n,decoded): finish(n,decoded)

def decoded_value_at(-U: Data, -A: Data, -C: Data, -B: Data, -H: Data, -V: Data, -I: Data, -J: Data,
  +c: Inherited.Code<A,C,B,H,V>, +ik: Fn.Code<H,I>, +vk: Fn.Code<V,J>, -fa: Fn.Code<A,U>, -fc: Fn.Code<C,U>, -a: A,
  +i: H, +component: C, +owned: Family.Member(A,C,H,Inherited.inclusion(A,C,B,H,V,c),a,i),
  +target: Ends.EqAt(H,C,C,Raw.target(A,C,H,Inherited.inclusion(A,C,B,H,V,c)),Fn.identity(C),i,component),
  unique: Inclusion.UniqueAt(A,C,H,I,Inherited.inclusion(A,C,B,H,V,c),ik,a),
  ir: Key.Respect(A,C,H,I,Inherited.inclusion(A,C,B,H,V,c),ik),
  vr: Key.Respect(C,B,V,J,Inherited.version(A,C,B,H,V,c),vk),
  +fiber: Family.Fiber<C,B,V,Inherited.version(A,C,B,H,V,c),component>,
  single: One.Single(Family.Fiber<C,B,V,Inherited.version(A,C,B,H,V,c),component>,J,Fiber.key(C,B,V,J,Inherited.version(A,C,B,H,V,c),vk,component)),
  +n: Z.Integer, +decoded: Inherited.Decoded(A,C,B,H,V,c,Family.index(C,B,V,Inherited.version(A,C,B,H,V,c),component,fiber),n)) ->
  Inherited.Value<A,C,B,H,V,c,a>:
  match c:
    case Inherited.Code{Raw.Code{isource,Fn.Code{it}},Raw.Code{Fn.Code{vs},Fn.Code{vt}},Fn.Code{d}}:
      match fiber:
        case Family.Fiber{v,member}:
          Inherited.Value{n,Inherited.Witness{i,v,owned,
            Equal.trans(C,it(i),component,vs(v),target,Equal.sym(C,vs(v),component,member)),decoded},
            m => witness => unique_witness(A,C,B,H,V,I,J,c,ik,vk,a,i,component,owned,target,unique,ir,vr,Family.Fiber{v,member},single,n,decoded,m,witness)}

def decoded_value(-U: Data, -A: Data, -C: Data, -B: Data, -H: Data, -V: Data, -I: Data, -J: Data,
  +c: Inherited.Code<A,C,B,H,V>, +ik: Fn.Code<H,I>, +vk: Fn.Code<V,J>, -fa: Fn.Code<A,U>, -fc: Fn.Code<C,U>, -a: A,
  +i: H, +component: C, +owned: Family.Member(A,C,H,Inherited.inclusion(A,C,B,H,V,c),a,i),
  +target: Ends.EqAt(H,C,C,Raw.target(A,C,H,Inherited.inclusion(A,C,B,H,V,c)),Fn.identity(C),i,component),
  unique: Inclusion.UniqueAt(A,C,H,I,Inherited.inclusion(A,C,B,H,V,c),ik,a),
  ir: Key.Respect(A,C,H,I,Inherited.inclusion(A,C,B,H,V,c),ik),
  vr: Key.Respect(C,B,V,J,Inherited.version(A,C,B,H,V,c),vk),
  +fiber: Family.Fiber<C,B,V,Inherited.version(A,C,B,H,V,c),component>,
  single: One.Single(Family.Fiber<C,B,V,Inherited.version(A,C,B,H,V,c),component>,J,Fiber.key(C,B,V,J,Inherited.version(A,C,B,H,V,c),vk,component)),
  result: Fn.RealizationAt(V,Z.Integer,Inherited.link_value(A,C,B,H,V,c),Family.index(C,B,V,Inherited.version(A,C,B,H,V,c),component,fiber))) ->
  Inherited.Value<A,C,B,H,V,c,a>:
  observe(V,Inherited.Value<A,C,B,H,V,c,a>,Inherited.link_value(A,C,B,H,V,c),Family.index(C,B,V,Inherited.version(A,C,B,H,V,c),component,fiber),
    n => decoded => decoded_value_at(U,A,C,B,H,V,I,J,c,ik,vk,fa,fc,a,i,component,owned,target,unique,ir,vr,fiber,single,n,Inherited.decoded(A,C,B,H,V,c,Family.index(C,B,V,Inherited.version(A,C,B,H,V,c),component,fiber),n,decoded)),result)

def from_fiber(-U: Data, -A: Data, -C: Data, -B: Data, -H: Data, -V: Data, -I: Data, -J: Data,
  +c: Inherited.Code<A,C,B,H,V>, +ik: Fn.Code<H,I>, +vk: Fn.Code<V,J>, -fa: Fn.Code<A,U>, -fc: Fn.Code<C,U>, -a: A,
  +i: H, +component: C, +owned: Family.Member(A,C,H,Inherited.inclusion(A,C,B,H,V,c),a,i),
  +target: Ends.EqAt(H,C,C,Raw.target(A,C,H,Inherited.inclusion(A,C,B,H,V,c)),Fn.identity(C),i,component),
  unique: Inclusion.UniqueAt(A,C,H,I,Inherited.inclusion(A,C,B,H,V,c),ik,a),
  ir: Key.Respect(A,C,H,I,Inherited.inclusion(A,C,B,H,V,c),ik),
  vr: Key.Respect(C,B,V,J,Inherited.version(A,C,B,H,V,c),vk),
  values: Fn.Realizes(V,Z.Integer,Inherited.link_value(A,C,B,H,V,c)),
  result: Family.Fiber<C,B,V,Inherited.version(A,C,B,H,V,c),component> & One.Single(Family.Fiber<C,B,V,Inherited.version(A,C,B,H,V,c),component>,J,Fiber.key(C,B,V,J,Inherited.version(A,C,B,H,V,c),vk,component))) -> Inherited.Value<A,C,B,H,V,c,a>:
  match result:
    case (fiber,single):
      +fiber: Family.Fiber<C,B,V,Inherited.version(A,C,B,H,V,c),component> = fiber
      decoded_value(U,A,C,B,H,V,I,J,c,ik,vk,fa,fc,a,i,component,owned,target,unique,ir,vr,fiber,single,values(Family.index(C,B,V,Inherited.version(A,C,B,H,V,c),component,fiber)))

def from_inclusion(-U: Data, -A: Data, -C: Data, -B: Data, -H: Data, -V: Data, -I: Data, -J: Data,
  +c: Inherited.Code<A,C,B,H,V>, +ik: Fn.Code<H,I>, +vk: Fn.Code<V,J>, -fa: Fn.Code<A,U>, -fc: Fn.Code<C,U>, -a: A,
  version: Multiplicity.TargetMultiplicity(C,B,V,J,Inherited.version(A,C,B,H,V,c),vk,One.range()),
  ir: Key.Respect(A,C,H,I,Inherited.inclusion(A,C,B,H,V,c),ik),
  vr: Key.Respect(C,B,V,J,Inherited.version(A,C,B,H,V,c),vk),
  values: Fn.Realizes(V,Z.Integer,Inherited.link_value(A,C,B,H,V,c)),
  at: Inclusion.At<U,A,C,H,I,Inherited.inclusion(A,C,B,H,V,c),ik,fa,fc,a>) -> Inherited.Value<A,C,B,H,V,c,a>:
  match at:
    case Inclusion.At{i,component,owned,target,literal,unique}:
      from_fiber(U,A,C,B,H,V,I,J,c,ik,vk,fa,fc,a,i,component,owned,target,unique,ir,vr,values,
        One.characterize(Family.Fiber<C,B,V,Inherited.version(A,C,B,H,V,c),component>,J,Fiber.key(C,B,V,J,Inherited.version(A,C,B,H,V,c),vk,component),version(component)))

# Literal inclusion and exactly one version per component produce a live unique value.
# [proof->req~formalcd-vc-semantics~1]
def values(-U: Data, -A: Data, -C: Data, -B: Data, -H: Data, -V: Data, -I: Data, -J: Data,
  +c: Inherited.Code<A,C,B,H,V>, +ik: Fn.Code<H,I>, +vk: Fn.Code<V,J>, +fa: Fn.Code<A,U>, +fc: Fn.Code<C,U>,
  inputs: Inputs<U,A,C,B,H,V,I,J,c,ik,vk,fa,fc>) -> Inherited.Values(A,C,B,H,V,c):
  match inputs:
    case Inputs{inclusion,version,ir,vr,decode}:
      a => from_inclusion(U,A,C,B,H,V,I,J,c,ik,vk,fa,fc,a,version,ir,vr,decode,inclusion(a))
