import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw
import ../span/Fixture.bend as Old
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../support/Fixture.bend as Support
import ./Iso.bend as Iso

# SoSyM B.1 Definition 2: parallel links keep identities under relabeling.
def parallel(-H: Data) -> Raw.Code<Unit,Unit,H>:
  Raw.Code{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}

def constant_key(-H: Data, -I: Data, +i: I) -> Fn.Code<H,I>:
  Fn.Code{x => i}

def full_code(-H: Data, -K: Data) -> Iso.Code<H,K>:
  Iso.Code{x => y => Unit}

def full_rel(-H: Data, -K: Data, +x: H, +y: K) ->
    Iso.Rel<Unit,Unit,H,K,parallel(H),parallel(K),full_code(H,K),x,y>:
  Iso.Rel{Iso.Witness{Unit{}},Ends.Ends{{==},{==}}}

# Arbitrarily many supports of one represented key give a single semantic link.
# [proof->req~span-examples~1]
def singleton(-H: Data, -I: Data, +support: H, +key: I) ->
    Iso.Iso<Unit,Unit,H,Unit,I,Unit,parallel(H),parallel(Unit),constant_key(H,I,key),Fn.identity(Unit)>:
  Iso.Iso{full_code(H,Unit),
    x => x2 => (Unit{},(Unit{},(full_rel(H,Unit,x,Unit{}),full_rel(H,Unit,x2,Unit{})))),
    y => y2 => (support,(support,(full_rel(H,Unit,support,y),full_rel(H,Unit,support,y2)))),
    x => x2 => y => y2 => same => first => second => Support.unit_equal(y,y2),
    x => x2 => y => y2 => same => first => second => {==}}

def duplicate() -> Iso.Iso<Unit,Unit,Bool,Unit,Unit,Unit,parallel(Bool),parallel(Unit),constant_key(Bool,Unit,Unit{}),Fn.identity(Unit)>:
  singleton(Bool,Unit,False{},Unit{})

# The unused Nat keys impose no additional isomorphism obligations.
def unused() -> Iso.Iso<Unit,Unit,Bool,Unit,Nat,Unit,parallel(Bool),parallel(Unit),constant_key(Bool,Nat,0n),Fn.identity(Unit)>:
  singleton(Bool,Nat,False{},0n)

def swap_code() -> Iso.Code<Bool,Bool>:
  Iso.Code{x => y => {Bool.not(x) == y : Bool}}

def swap_rel(+x: Bool, +y: Bool, +eq: {Bool.not(x) == y : Bool}) ->
    Iso.Rel<Unit,Unit,Bool,Bool,parallel(Bool),parallel(Bool),swap_code(),x,y>:
  Iso.Rel{Iso.Witness{eq},Ends.Ends{{==},{==}}}

def not_reflect(+x: Bool, +y: Bool, same: {Bool.not(x) == Bool.not(y) : Bool}) -> {x == y : Bool}:
  Equal.trans(Bool,x,Bool.not(Bool.not(x)),y,
    Equal.sym(Bool,Bool.not(Bool.not(x)),x,Old.bool_involution(x)),
    Equal.trans(Bool,Bool.not(Bool.not(x)),Bool.not(Bool.not(y)),y,
      Equal.cong(Bool,Bool,Bool.not,Bool.not(x),Bool.not(y),same),Old.bool_involution(y)))

def swap_out(+x: Bool, +x2: Bool, +y: Bool, +y2: Bool, same: {x == x2 : Bool},
             first: Iso.Rel<Unit,Unit,Bool,Bool,parallel(Bool),parallel(Bool),swap_code(),x,y>,
             second: Iso.Rel<Unit,Unit,Bool,Bool,parallel(Bool),parallel(Bool),swap_code(),x2,y2>) -> {y == y2 : Bool}:
  match first second:
    case Iso.Rel{Iso.Witness{xy},ends} Iso.Rel{Iso.Witness{x2y2},ends2}:
      Equal.trans(Bool,y,Bool.not(x),y2,Equal.sym(Bool,Bool.not(x),y,xy),
        Equal.trans(Bool,Bool.not(x),Bool.not(x2),y2,Equal.cong(Bool,Bool,Bool.not,x,x2,same),x2y2))

def swap_in(+x: Bool, +x2: Bool, +y: Bool, +y2: Bool, same: {y == y2 : Bool},
            first: Iso.Rel<Unit,Unit,Bool,Bool,parallel(Bool),parallel(Bool),swap_code(),x,y>,
            second: Iso.Rel<Unit,Unit,Bool,Bool,parallel(Bool),parallel(Bool),swap_code(),x2,y2>) -> {x == x2 : Bool}:
  match first second:
    case Iso.Rel{Iso.Witness{xy},ends} Iso.Rel{Iso.Witness{x2y2},ends2}:
      not_reflect(x,x2,Equal.trans(Bool,Bool.not(x),y,Bool.not(x2),xy,
        Equal.trans(Bool,y,y2,Bool.not(x2),same,Equal.sym(Bool,Bool.not(x2),y2,x2y2))))

# [proof->req~span-examples~1]
def swap() -> Iso.Iso<Unit,Unit,Bool,Bool,Bool,Bool,parallel(Bool),parallel(Bool),Fn.identity(Bool),Fn.identity(Bool)>:
  Iso.Iso{swap_code(),
    x => x2 => (Bool.not(x),(Bool.not(x2),(swap_rel(x,Bool.not(x),{==}),swap_rel(x2,Bool.not(x2),{==})))),
    y => y2 => (Bool.not(y),(Bool.not(y2),(swap_rel(Bool.not(y),y,Old.bool_involution(y)),swap_rel(Bool.not(y2),y2,Old.bool_involution(y2))))),
    swap_out,swap_in}

def twice() -> Iso.Iso<Unit,Unit,Bool,Bool,Bool,Bool,parallel(Bool),parallel(Bool),Fn.identity(Bool),Fn.identity(Bool)>:
  Iso.trans(Unit,Unit,Bool,Bool,Bool,Bool,Bool,Bool,parallel(Bool),parallel(Bool),parallel(Bool),
    Fn.identity(Bool),Fn.identity(Bool),Fn.identity(Bool),swap(),swap())

def read_forward(-H: Data, -K: Data, -code: Iso.Code<H,K>, -x: H,
                 result: Iso.ForwardAt(Unit,Unit,H,K,parallel(H),parallel(K),code,x)) -> K:
  match result:
    case (y,rel):
      y

def observe(-H: Data, -K: Data, -I: Data, -J: Data, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>,
            e: Iso.Iso<Unit,Unit,H,K,I,J,parallel(H),parallel(K),fi,gi>, +x: H) -> K:
  read_forward(H,K,Iso.code(Unit,Unit,H,K,I,J,parallel(H),parallel(K),fi,gi,e),x,
    Iso.forward(Unit,Unit,H,K,I,J,parallel(H),parallel(K),fi,gi,e,x))

def no_singleton_pair(+code: Iso.Code<Bool,Unit>,
                      into: Iso.Into(Unit,Unit,Bool,Unit,Bool,Unit,parallel(Bool),parallel(Unit),Fn.identity(Bool),Fn.identity(Unit),code),
                      +y: Unit, +y2: Unit,
                      first: Iso.Rel<Unit,Unit,Bool,Unit,parallel(Bool),parallel(Unit),code,False{},y>,
                      second: Iso.Rel<Unit,Unit,Bool,Unit,parallel(Bool),parallel(Unit),code,True{},y2>) -> Empty:
  Logic.false_true(into(False{},True{},y,y2,Support.unit_equal(y,y2),first,second))

def no_singleton_finish(+code: Iso.Code<Bool,Unit>,
                        into: Iso.Into(Unit,Unit,Bool,Unit,Bool,Unit,parallel(Bool),parallel(Unit),Fn.identity(Bool),Fn.identity(Unit),code),
                        result: Iso.PairAt(Unit,Unit,Bool,Unit,parallel(Bool),parallel(Unit),code,False{},True{})) -> Empty:
  match result:
    case (y,(y2,(first,second))):
      no_singleton_pair(code,into,y,y2,first,second)

# [proof->req~span-examples~1]
def no_singleton(e: Iso.Iso<Unit,Unit,Bool,Unit,Bool,Unit,parallel(Bool),parallel(Unit),Fn.identity(Bool),Fn.identity(Unit)>) -> Empty:
  match e:
    case Iso.Iso{code,forth,back,out,into}:
      no_singleton_finish(code,into,forth(False{},True{}))

def no_duplicate_parallel_finish(+code: Iso.Code<Bool,Bool>,
                                 out: Iso.Out(Unit,Unit,Bool,Bool,Unit,Bool,parallel(Bool),parallel(Bool),constant_key(Bool,Unit,Unit{}),Fn.identity(Bool),code),
                                 result: Iso.BackAt(Unit,Unit,Bool,Bool,parallel(Bool),parallel(Bool),code,False{},True{})) -> Empty:
  match result:
    case (x,(x2,(first,second))):
      Logic.false_true(out(x,x2,False{},True{},{==},first,second))

# This fails even though both raw support carriers are Bool. Global coherence
# must compare different supports representing the same original link.
# [proof->req~span-examples~1]
def no_duplicate_parallel(e: Iso.Iso<Unit,Unit,Bool,Bool,Unit,Bool,parallel(Bool),parallel(Bool),constant_key(Bool,Unit,Unit{}),Fn.identity(Bool)>) -> Empty:
  match e:
    case Iso.Iso{code,forth,back,out,into}:
      no_duplicate_parallel_finish(code,out,back(False{},True{}))

def empty() -> Iso.Iso<Unit,Unit,Empty,Empty,Empty,Empty,parallel(Empty),parallel(Empty),Fn.identity(Empty),Fn.identity(Empty)>:
  Iso.refl(Unit,Unit,Empty,Empty,parallel(Empty),Fn.identity(Empty))

def infinite() -> Iso.Iso<Unit,Unit,Nat,Nat,Nat,Nat,parallel(Nat),parallel(Nat),Fn.identity(Nat),Fn.identity(Nat)>:
  Iso.refl(Unit,Unit,Nat,Nat,parallel(Nat),Fn.identity(Nat))

# An endpoint-preserving candidate still has to preserve and reflect identity.
# The mutation changes this action to a constant, keeping its type/endpoints.
def candidate(x: Bool) -> Bool:
  Bool.not(x)

def candidate_live() -> Fn.Realizes(Bool,Bool,Fn.Code{candidate}):
  x => (candidate(x),{==})

def candidate_endpoints(+x: Bool) -> Ends.Ends<Unit,Unit,Bool,Bool,parallel(Bool),parallel(Bool),x,candidate(x)>:
  Ends.Ends{{==},{==}}

def unit_tag(x: Unit) -> Nat:
  match x:
    case Unit{}:
      1n

def duplicate_forward(+x: Bool) -> Unit:
  observe(Bool,Unit,Unit,Unit,constant_key(Bool,Unit,Unit{}),Fn.identity(Unit),duplicate(),x)

def read_unused_backward(-u: Unit,
                          result: Iso.BackwardAt(Unit,Unit,Bool,Unit,parallel(Bool),parallel(Unit),full_code(Bool,Unit),u)) -> Bool:
  match result:
    case (x,rel):
      x

def unused_backward(+u: Unit) -> Bool:
  read_unused_backward(u,Iso.backward(Unit,Unit,Bool,Unit,Nat,Unit,parallel(Bool),parallel(Unit),constant_key(Bool,Nat,0n),Fn.identity(Unit),unused(),u))

def unused_key(+x: Bool) -> Nat:
  Fn.observe(Bool,Nat,constant_key(Bool,Nat,0n),x,y => (0n,{==}))

def main() -> List<&2,Nat>:
  [Logic.bool_tag(candidate(False{})),Logic.bool_tag(candidate(True{})),
   Logic.bool_tag(observe(Bool,Bool,Bool,Bool,Fn.identity(Bool),Fn.identity(Bool),swap(),False{})),
   Logic.bool_tag(observe(Bool,Bool,Bool,Bool,Fn.identity(Bool),Fn.identity(Bool),twice(),True{})),
   observe(Nat,Nat,Nat,Nat,Fn.identity(Nat),Fn.identity(Nat),infinite(),5n),
   unit_tag(duplicate_forward(True{})),unused_key(unused_backward(Unit{}))]
